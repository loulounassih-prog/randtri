# bigjump

**One big jump or a democratic move?** When a portfolio crashes, does one stock carry the loss, or does everything fall a little? This project answers the question on 21 years of US equities and 76 years of the S&P 500, with the probability of sums of random variables conditioned on their total. The same mechanism governs the maximum degree of random triangulations, the subject of this repository.

It is an empirical research project, not a trading strategy: it states hypotheses, tests them against benchmarks and null models, and reports what holds and what does not. A last study checks out of sample whether the findings give better risk forecasts: value at risk and expected shortfall of the index, the worst day of the coming year, and a risk overlay for market-neutral portfolios.

## The idea in one paragraph

Take $N$ independent variables and condition on their sum being very negative. Two regimes appear:
- **democratic**: the deficit is shared, and the largest loss behaves as if nothing had happened. This happens for light tails, or moderate deviations;
- **one big jump**: a single variable absorbs the deficit. This happens for heavy tails and large deviations.

For stocks, whose tails have an index close to 3, independence would put most crash days in the big-jump regime. The data say otherwise, and the gap measures how much of a crash is systematic. Removing the market factor gives the setting where the big-jump theory should apply, and there it can be tested directly.

## Key findings

**What happens in a crash** (49 large US stocks, 2005–2026; S&P 500, 1950–2026)
- **Crash days are democratic.** On the 1% worst days of an equal-weighted portfolio, the worst stock carries 6.5% of the loss on average. Independent stocks with the same fat tails would make it 98.5%. One market factor explains the gap; residual volatility rising with market stress explains most of the rest.
- **Even without the market, the big jump never comes.** In market-neutral portfolios, the probability that one stock carries half of a large loss stays near 0.2, where the heavy-tail theory predicts 0.78 (at 4.5 standard deviations). Two reasons: the far tail of idiosyncratic returns is thinner than the usual Student-$t$ fit, and a volatility common to all stocks adds 75% to 85% more large losses, all of them shared.
- **Capitalisation-weighted crashes follow the megacaps.** Since 2015 the effective number of stocks has fallen from 32 to 13, and the worst stock's share of crash-day losses has risen from 15% to 22%.
- **Financials carry the crashes**, in all of the 12 longest crash episodes, including those that were not banking crises.
- **The worst days of the S&P 500 come in clusters of 2 to 3 days**, and volatility clustering explains most of it: after a GJR-GARCH filter, the extremal index rises from 0.31–0.51 to 0.90–0.94.

**What it gives out of sample** (every forecast from the past only)
- **Only the full McNeil–Frey model gets tail risk right.** Over 16,600 daily forecasts since 1961, historical simulation, a Gaussian model and GARCH-$t$ all have too many 99% VaR violations (1.29–1.84% instead of 1%). The asymmetric GJR model comes close but its expected shortfall is too low. With a generalized Pareto tail on its residuals, it passes every test (0.98% violations).
- **An in-sample result that does not survive.** In sample, correcting for clustering improved the forecast of the worst day of the year. Out of sample it makes it worse, because the extremal index drifts over the decades; the plain historical forecast does best.
- **Common volatility helps market-neutral risk models, modestly.** Adding it to a specific-risk model improves the volatility forecasts significantly (t = −3.0) and gives 11% fewer 3-sigma surprises than the standard model, but its edge over that model is not significant.

![A2](docs/figures/A2_idiosyncratic_big_jump.png)

*Market-neutral portfolios: probability that the worst stock carries more than half of the loss. Left: observed, against the i.i.d. Student-$t$ theory. Right: the checks that remove one kind of dependence at a time.*

## Documentation

| page | content |
|---|---|
| [docs/RESULTS.md](docs/RESULTS.md) | every result, with figures and tables, and the verdict on each hypothesis |
| [docs/METHODS.md](docs/METHODS.md) | the hypotheses, the theory, and how each one is tested |
| [docs/DESIGN.md](docs/DESIGN.md) | the choices made and why; the problems met and how they were solved |
| [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) | code layout, data flow, conventions, tests |
| [CHANGELOG.md](CHANGELOG.md) | versions |

## Running it

```bash
cd applications/bigjump
pip install -e ".[real,test]"     # numpy, scipy, pandas, matplotlib, yfinance, pytest
pytest -q                          # 20 tests, offline, under a minute

python scripts/run_synthetic.py    # whole pipeline on a synthetic market, no internet (about 1 minute)
python scripts/run_real.py         # real data: downloads once into data/, then works offline
python scripts/run_real.py --quick # fewer Monte Carlo samples
python scripts/run_real.py --csv returns.csv --index-csv index.csv --caps-csv caps.csv   # your own data
python scripts/theory_phase_diagram.py
python scripts/publish_figures.py  # copies results_real/*.png into docs/figures/ for the README
```

Everything also runs without installation (`python scripts/...` from the project folder).

## Repository layout

```
bigjump/     the package: library modules, studies/ (one module per question), pipeline
scripts/     run_real.py, run_synthetic.py, theory_phase_diagram.py, publish_figures.py
tests/       pytest, offline
docs/        methods, results, design notes, architecture, and the figures of the real run
results_synthetic/   full output on the synthetic market
```

Details in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

## Limits

- The universe is today's 50 large US stocks: survivorship bias, and no small caps.
- Share counts from Yahoo start between 2009 and 2016, so the capitalisation-weighted study covers 2015–2026 only. With a full history (CRSP, for instance), `--caps-csv` takes it directly.
- The factor models are statistical (principal components). In studies A and B they are estimated on the whole sample; study C re-estimates them on the past only.
- The coverage check of study B is in sample; study C repeats it out of sample, where its conclusion does not hold.
- Study C covers one index and one universe of 49 stocks; its risk models use parameters fixed in advance, not tuned.

## Related work

- The library [`randtri`](../../README.md) of this repository: exact samplers and the maximum degree of random triangulations and dissections of a polygon, the same conditioned-sum mechanism.
- [`stock_hubs`](../stock_hubs/README.md): the other finance study of this repository, on correlation networks.

## Citing and license

See [CITATION.cff](../../CITATION.cff) and [LICENSE](../../LICENSE) (MIT) at the root of the repository.

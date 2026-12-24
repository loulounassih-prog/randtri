# Architecture

## Layout

```
bigjump/
├── bigjump/                     the Python package
│   ├── conditional.py           exact Monte Carlo for i.i.d. variables conditioned on their sum
│   ├── models.py                Student-t and Gaussian laws, a one-factor model
│   ├── stats.py                 Hill estimator, extremal index, block bootstrap, Poisson counts
│   ├── factors.py               principal-component factor models, bootstrap simulation
│   ├── garch.py                 GARCH(1,1)-t and GJR-GARCH-t: fit, simulation, worst-day paths
│   ├── risk.py                  VaR and ES (Gaussian, Student-t, GPD), backtests, QLIKE, Diebold-Mariano
│   ├── concentration.py         contributions, crash days, concentration, episodes, sectors
│   ├── data.py                  universe, downloads with a cache, market capitalisations
│   ├── synthetic.py             a synthetic market for offline tests
│   ├── studies/                 one module per question
│   │   ├── _common.py           figure style, shared helpers
│   │   ├── a1_crash_days.py     A1: who carried the crash days?
│   │   ├── a2_market_neutral.py A2: market-neutral portfolios and the dependence checks
│   │   ├── a3_a5_weights_sectors.py  A3 to A5: capitalisation weights, sectors, named days
│   │   ├── b_clustering.py      B: clustering of extreme days, GARCH filtering, coverage
│   │   ├── c1_tail_forecasts.py C1: out-of-sample VaR, ES and worst day of the year
│   │   └── c2_risk_overlay.py   C2: risk models and overlay for market-neutral books
│   ├── report.py                REPORT.md and results.json
│   └── pipeline.py              run_all: runs every study
├── scripts/
│   ├── run_real.py              real data (Yahoo, cached in data/) -> results_real/
│   ├── run_synthetic.py         synthetic market, offline -> results_synthetic/
│   ├── theory_phase_diagram.py  theory only: the big-jump transition for i.i.d. laws
│   └── publish_figures.py       results_real/ -> docs/figures/ (tracked by git)
├── tests/                       pytest, offline, under a minute
├── docs/                        METHODS, RESULTS, DESIGN, this page, and the real figures
└── results_synthetic/           full output on the synthetic market
```

The tests run on Linux and Windows at every push, with those of the whole repository.

The library modules know nothing about the studies; the studies know nothing about where the data come from. Only the scripts deal with files and downloads.

## Data flow

```mermaid
flowchart LR
    Y[Yahoo Finance] -->|download once| C[(data/ CSV cache)]
    C --> D[data.py: returns, capitalisations]
    CSV[your own CSV files] --> D
    S[synthetic.py] --> P
    D --> P[pipeline.run_all]
    P --> A1[A1 crash days]
    P --> A2[A2 market-neutral]
    P --> A3[A3-A5 weights, sectors]
    P --> B[B clustering]
    P --> C[C out-of-sample risk]
    A1 & A2 & A3 & B & C --> R[results.json]
    R --> M[REPORT.md]
    A1 & A2 & A3 & B & C --> F[figures]
```

## Conventions

- **A study is a function** `study_x(data..., out, rng, **parameters) -> dict`. It writes its figures to `out` and returns plain numbers and lists. No study reads files or downloads anything.
- **One random generator** per run, created from the seed in `run_all` and passed down. Two runs with the same seed and data give the same numbers.
- **`quick=True`** divides the Monte Carlo sizes (and the numbers of books and simulated paths) by about four, for tests and trial runs. Published numbers use the full sizes.
- **Numbers in the documentation come from a report.** `REPORT.md` is generated from `results.json`; nothing is typed by hand.
- **Files are written in UTF-8**, explicitly (Windows defaults to another encoding).

## Adding a study

1. Write `bigjump/studies/my_study.py` with a function `study_my(data, out, rng, ...)` that returns a dict and saves its figures with `_common.save`.
2. Export it in `bigjump/studies/__init__.py` and call it in `pipeline.run_all`.
3. Add its section to `report.py`.
4. Add a test, and check that `scripts/run_synthetic.py` still runs.

## Tests

| test | what it checks |
|---|---|
| `test_conditional_matches_rejection` | the conditional Monte Carlo against brute-force rejection |
| `test_regimes` | big jump for Student-$t$, democratic for Gaussian, at a large loss |
| `test_extremal_index`, `test_hill` | estimators on series with a known answer |
| `test_pca_recovers_market_factor`, `test_factor_bootstrap_shapes_and_moments` | factor model and its simulation |
| `test_garch_fit_recovers_parameters`, `test_gjr_fit` | maximum likelihood on simulated GARCH and GJR series |
| `test_compound_poisson_pmf` | the Panjer recursion: total mass, mean, dispersion, Poisson limit |
| `test_concentration_helpers` | weights, contributions, concentration and episodes on small examples |
| `test_split_adjusted_shares` | split handling: raw counts, already adjusted counts, a reporting error |
| `test_reliable_start` | start of the capitalisation study: waits for heavy unreported stocks, tolerates light ones |
| `test_checks_detect_common_volatility` | the A2 checks on a panel with a common volatility only: excess of large losses, removed by the daily median |
| `test_var_es_normal_and_t`, `test_gpd_tail_on_pareto` | VaR and ES formulas against known values and Monte Carlo; the GPD tail on Pareto data |
| `test_coverage_tests` | Kupiec and Christoffersen: correct hits pass, too many hits and clustered hits are rejected |
| `test_diebold_mariano_and_qlike` | a correct variance forecast beats a wrong one; equal forecasts are not separated |
| `test_c1_on_a_garch_series` | on a simulated GARCH series, the GARCH-type models have about 1% violations at 99% |
| `test_c2_detects_common_volatility` | the C2 test finds a common volatility when there is one, and not when there is none |
| `test_pipeline_runs` | the whole pipeline on a small synthetic market |

The real-data download is not tested automatically (it needs the network); `load_market_caps` prints sanity checks at each run instead.

"""Run every study and write the outputs: figures, results.json and REPORT.md.

    from bigjump.pipeline import run_all
    run_all(returns, index_returns, "results", sectors, caps=caps)

The studies live in bigjump/studies (one module per question); this module only chains them, with
one random generator so that a run is reproducible from its seed."""
import json
import os
import numpy as np

from .studies import study_a1, study_a2, study_a345, study_b, study_c1, study_c2
from .report import write_report, jsonable


def run_all(returns, index, out, sectors, caps=None, seed=0, quick=False, title="Results"):
    """Run studies A, B and C.

    returns: DataFrame (dates x tickers) of daily returns. index: Series of daily index returns.
    sectors: ticker -> sector. caps: optional DataFrame of market capitalisations (dates x tickers),
    starting when they are reliable. quick: fewer Monte Carlo samples (about 5 times faster)."""
    os.makedirs(out, exist_ok=True)
    rng = np.random.default_rng(seed)
    n_mc = 4000 if quick else 20000
    T_sim = 20000 if quick else 60000
    res = {}
    res["A1"] = study_a1(returns, out, rng, T_sim=T_sim, n_mc=n_mc)
    res["A2"] = study_a2(returns, out, rng, n_signs=10 if quick else 40, n_mc=n_mc, sectors=sectors,
                         n_iid_days=100000 if quick else 400000)
    res["A345"] = study_a345(returns, caps, sectors, out)
    res["B"] = study_b(index, out, rng, B=40 if quick else 200)
    res["C1"] = study_c1(index, out, rng, n_paths=500 if quick else 2000)
    res["C2"] = study_c2(returns, out, rng, n_books=50 if quick else 200)
    res = jsonable(res)
    # explicit UTF-8: the results contain non-ASCII symbols (theta), and Windows defaults to cp1252
    with open(os.path.join(out, "results.json"), "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=1, ensure_ascii=False)
    write_report(res, out, title)
    return res

"""The full pipeline on a synthetic market (no internet needed).

The synthetic market has a GARCH market factor, sector factors, Student-t idiosyncratic returns,
rare single-stock collapses and market capitalisations, so that every analysis has something to
find. It is also the integration test of the pipeline.

    python scripts/run_synthetic.py --out results_synthetic
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # run without installing
import argparse
from bigjump.synthetic import synthetic_market
from bigjump.pipeline import run_all


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="results_synthetic")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--quick", action="store_true", help="fewer Monte Carlo samples")
    a = ap.parse_args()
    m = synthetic_market(seed=a.seed)
    run_all(m["returns"], m["index"], a.out, m["sectors"], caps=m["caps"], seed=a.seed, quick=a.quick,
            title="Synthetic market: results")
    print("report written to", os.path.join(a.out, "REPORT.md"))


if __name__ == "__main__":
    main()

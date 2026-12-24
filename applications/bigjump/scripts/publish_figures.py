"""Copy the figures of a real-data run into docs/figures/, where the README shows them.

    python scripts/publish_figures.py                 # from results_real/
    python scripts/publish_figures.py --src my_run    # from another output folder

results_real/ is not tracked by git (it sits next to the downloaded data); docs/figures/ is.
"""
import argparse
import glob
import os
import shutil

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", default=os.path.join(ROOT, "results_real"))
    ap.add_argument("--dst", default=os.path.join(ROOT, "docs", "figures"))
    a = ap.parse_args()
    files = sorted(glob.glob(os.path.join(a.src, "*.png"))) + [p for p in [os.path.join(a.src, "REPORT.md")] if os.path.exists(p)]
    if not files:
        raise SystemExit(f"no figures in {a.src}: run scripts/run_real.py first")
    os.makedirs(a.dst, exist_ok=True)
    for f in files:
        shutil.copy2(f, a.dst)
        print("copied", os.path.relpath(f, ROOT), "->", os.path.relpath(os.path.join(a.dst, os.path.basename(f)), ROOT))

"""Shared by the applications: download once, one figure style."""
import json
import pathlib
import urllib.request

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLUE, ORANGE, GREEN, RED, GREY = "#286DB2", "#B9770E", "#35885D", "#C0392B", "#65717E"
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "legend.fontsize": 8, "xtick.labelsize": 8, "ytick.labelsize": 8,
                     "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False,
                     "savefig.dpi": 200, "savefig.bbox": "tight"})


def fetch(url, path):
    """Download url to path unless it is already there."""
    path = pathlib.Path(path)
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(path.suffix + ".part")
        with urllib.request.urlopen(url, timeout=120) as r, open(tmp, "wb") as f:
            while block := r.read(1 << 20):
                f.write(block)
        tmp.rename(path)
    return path


def panel(ax, letter):
    ax.text(-0.16, 1.04, letter, transform=ax.transAxes, fontweight="bold", fontsize=10)


def save(folder, fig, summary):
    folder = pathlib.Path(folder)
    folder.mkdir(exist_ok=True)
    fig.savefig(folder / "figure.png")
    (folder / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

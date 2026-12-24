"""Build trees.csv from the Open Tree of Life study repository: one binary tree per study.

    python collect.py            # downloads the studies listed in studies.txt (about 200 MB, several minutes)

studies.txt is a uniform sample of 1,500 study files, drawn once and pinned to a commit of the repository.
In each study we keep the largest fully resolved tree with at least 20 leaves; trees.csv is in the
repository, so run.py works without this step."""
import csv
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from common import fetch
from ladders import longest_ladder

COMMIT = "6607d70105f920a6359886e566d529d579829321"
RAW = "https://raw.githubusercontent.com/OpenTreeOfLife/phylesystem-1/"


def trees(study):
    for group in study["nexml"].get("treesById", {}).values():
        for tid, t in group.get("treeById", {}).items():
            edges = t.get("edgeBySourceId") or {}
            children = {u: [e["@target"] for e in d.values()] for u, d in edges.items()}
            inner = {c for ch in children.values() for c in ch}
            root = t.get("^ot:rootNodeId") or next((u for u in children if u not in inner), None)
            if children and root is not None:
                rooted = bool(t.get("^ot:specifiedRoot")) and not t.get("^ot:unrootedTree")
                yield tid, children, root, rooted


def best_tree(study):
    best = None
    for tid, children, root, rooted in trees(study):
        x = longest_ladder(children, root)
        if x and x[1] >= 20 and (best is None or x[1] > best[1]):
            best = (tid, x[1], x[0], int(rooted))
    return best


def main(folder=None):
    folder = pathlib.Path(folder or HERE / "data")
    rows, read = [], 0
    for name in (HERE / "studies.txt").read_text().split():
        path = folder / name
        if not path.exists():
            fetch(RAW + COMMIT + "/" + name, path)
        try:
            study = json.loads(path.read_text(encoding="utf-8"))
        except ValueError:
            continue
        read += 1
        b = best_tree(study)
        if b:
            rows.append((path.stem,) + b)
    with open(HERE / "trees.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["study", "tree", "leaves", "longest_ladder", "rooted"])
        w.writerows(rows)
    print(read, "studies read,", len(rows), "with a resolved tree of 20 leaves or more")


if __name__ == "__main__":
    main(*sys.argv[1:])

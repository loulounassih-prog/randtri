"""Brackets that open and close between two consecutive words of a sentence.

A dependency tree gives one group per word that has dependents: the word and everything below it.
Between two consecutive words, some groups end and some begin. In a triangulated polygon, the number
of groups that end or begin at a point is the degree of a vertex (working notes, chapters F and G)."""
import numpy as np


def read_conllu(path):
    """List of sentences; each one is an array of heads (-1 for the root), punctuation removed."""
    out, block = [], []
    for line in open(path, encoding="utf-8"):
        line = line.rstrip("\n")
        if line and not line.startswith("#"):
            f = line.split("\t")
            if f[0].isdigit():
                block.append((int(f[0]), int(f[6]), f[3], f[7].split(":")[0]))
        elif not line and block:
            out.append(_heads(block))
            block = []
    if block:
        out.append(_heads(block))
    return [h for h in out if h is not None and len(h) > 2]


def _heads(block):
    head = {i: h for i, h, _, _ in block}
    drop = {i for i, _, pos, rel in block if pos == "PUNCT" or rel == "punct"}
    keep = [i for i, _, _, _ in block if i not in drop]
    new = {i: k for k, i in enumerate(keep)}
    res = []
    for i in keep:
        h = head[i]
        while h in drop:                               # rare: a word attached to a punctuation mark
            h = head[h]
        res.append(new.get(h, -1))
    return np.array(res) if res.count(-1) == 1 else None


def children(heads):
    ch = [[] for _ in heads]
    root = -1
    for i, h in enumerate(heads):
        if h < 0:
            root = i
        else:
            ch[h].append(i)
    return ch, root


def counts(heads):
    """(ends, starts): for each of the n - 1 gaps, how many distinct groups end or begin there.
    Groups have at least two words; the whole sentence does not count."""
    n = len(heads)
    ch, root = children(heads)
    order, st = [], [root]
    while st:
        u = st.pop()
        order.append(u)
        st += ch[u]
    lo, hi = np.arange(n), np.arange(n)
    for u in reversed(order):
        for c in ch[u]:
            lo[u], hi[u] = min(lo[u], lo[c]), max(hi[u], hi[c])
    ends, starts = np.zeros(n + 1, int), np.zeros(n + 1, int)
    for a, b in {(a, b) for a, b in zip(lo, hi) if b > a and (a, b) != (0, n - 1)}:
        starts[a] += 1
        ends[b + 1] += 1
    return ends[1:n], starts[1:n]


def random_order(heads, rng):
    """The same tree, words reordered at random without crossings: every head is placed uniformly
    among its dependents' blocks, which are shuffled."""
    ch, root = children(heads)
    out = []

    def place(u):
        blocks = ch[u] + [u]
        for i in rng.permutation(len(blocks)):
            b = blocks[i]
            if b == u:
                out.append(u)
            else:
                place(b)
    place(root)
    new = np.empty(len(heads), int)
    new[out] = np.arange(len(heads))
    return np.array([-1 if heads[u] < 0 else new[heads[u]] for u in out])


def ratio(x, k0=1):
    """Ratio r of a geometric tail fitted on the values x >= k0 (maximum likelihood)."""
    y = x[x >= k0] - k0
    return y.mean() / (1 + y.mean())

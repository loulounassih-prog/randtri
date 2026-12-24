"""Longest ladder of a binary phylogenetic tree, and its exact law under three models of random trees.

A ladder is a chain of internal nodes that each have exactly one leaf child (Colijn and Gardy, 2014).
In the language of the paper it is a run of one-child nodes in the tree of internal nodes, that is a
fan in the dual triangulation, and its law is a "longest repetition" (working notes, chapter B)."""
import numpy as np


def longest_ladder(children, root):
    """(longest ladder, number of leaves) of the tree given by a dict node -> list of children.
    Nodes with a single child are contracted. Returns None if some node has three children or more."""
    def skip(u):
        while len(children.get(u, ())) == 1:
            u = children[u][0]
        return u
    best = leaves = 0
    stack = [(skip(root), 0)]
    while stack:
        u, run = stack.pop()
        ch = [skip(c) for c in children.get(u, ())]
        if not ch:
            leaves += 1
            continue
        if len(ch) != 2:
            return None
        inner = [c for c in ch if children.get(c)]
        run = run + 1 if len(inner) == 1 else 0
        best = max(best, run)
        stack += [(c, run) for c in ch]
    return best, leaves


def split_law(n, model):
    """Probabilities that the root of a tree with n leaves has a = 1, ..., n-1 leaves on its left."""
    a = np.arange(1, n, dtype=float)
    if model == "yule":                               # pure birth process, also the coalescent
        return np.full(n - 1, 1.0 / (n - 1))
    if model == "aldous":                             # beta = -1 of Aldous (1996)
        w = 1.0 / (a * (n - a))
    elif model == "uniform":                          # all labelled trees equally likely (PDA)
        t = np.cumsum(np.log(np.concatenate([[1.0], (4 * a[:-1] - 2) / (a[:-1] + 1) / 4])))
        w = np.exp(t + t[::-1])
    else:
        raise ValueError(model)
    return w / w.sum()


def ladder_law(n_max, model, r_max=60):
    """Array P[n, r] = P(longest ladder < r) for trees with n <= n_max leaves, by an exact recurrence."""
    A = np.zeros((n_max + 1, r_max + 1))              # A[n, r]: no ladder of length r
    A[1:3, 1:] = 1.0
    G = np.zeros((r_max + 1, r_max + 1))              # G[r, j]: moreover the ladder at the root has length j
    G[1:, 0] = 1.0
    keep = np.tril(np.ones((r_max + 1, r_max + 1)), -1)   # j <= r - 1
    for n in range(3, n_max + 1):
        q = split_law(n, model)
        new = np.zeros_like(G)
        new[:, 1:] = 2 * q[0] * G[:, :-1]
        if n > 3:
            new[:, 0] = np.einsum("i,ir,ir->r", q[1:-1], A[2:n - 1], A[n - 2:1:-1])
        G = new * keep
        A[n] = G.sum(1)
    return A


def mean_from_law(P):
    return (1.0 - P[:, 1:]).sum(1)

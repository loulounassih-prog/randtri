"""From Lukasiewicz sequences to triangulations, dissections and stacked triangulations.

Vertices of the polygon P_n are labelled 1..n; returned degree arrays have deg[0] unused
and deg[i] = number of diagonals at vertex i (for stacked triangulations: number of edges)."""
import numpy as np


def _subtree_ends(seq):
    """Parent and end of subtree (last vertex in depth-first order) of each vertex, 0-indexed."""
    N = len(seq)
    parent = np.full(N, -1, dtype=np.int64)
    end = np.zeros(N, dtype=np.int64)
    stack, rem = [], []
    for p in range(N):
        c = int(seq[p])
        if stack:
            parent[p] = stack[-1]
            rem[-1] -= 1
        if c > 0:
            stack.append(p)
            rem.append(c)
        else:
            end[p] = p
            while stack and rem[-1] == 0:
                end[stack.pop()] = p
                rem.pop()
    return parent, end


def triangulation_degrees(seq):
    """Degrees of the triangulation of P_n (n = len(seq) + 1) whose blue tree has Lukasiewicz
    sequence `seq` (vertex i of the polygon = i-th vertex in depth-first order).

    Uses deg(i) = c_B(i) + rho_B(i), where rho_B(i) = #{s : e(s) = i - 1} if i - 1 is a leaf."""
    seq = np.asarray(seq)
    M = len(seq)
    n = M + 1
    _, end = _subtree_ends(seq)
    G = np.bincount(end, minlength=M)  # G[p] = #{s : e(s) = p}
    deg = np.zeros(n + 1, dtype=np.int64)
    deg[1] = seq[0] - 1
    c = seq
    for i in range(2, n):  # polygon vertex i = tree index i-1
        deg[i] = c[i - 1] + (G[i - 2] if c[i - 2] == 0 else 0)
    deg[n] = G[M - 1] - 2
    return deg


def triangulation_edges(seq):
    """Diagonals of the triangulation coded by the blue tree: edges (m(i), i) and (i, M(i)),
    with m(i) the parent of i and M(i) = e(i) + 1, minus the sides of the polygon."""
    seq = np.asarray(seq)
    M = len(seq)
    n = M + 1
    parent, end = _subtree_ends(seq)
    edges = set()
    for v in range(1, M):
        a, b = parent[v] + 1, v + 1
        edges.add((min(a, b), max(a, b)))
    for v in range(M):
        a, b = v + 1, end[v] + 2
        edges.add((min(a, b), max(a, b)))
    return sorted(e for e in edges if e[1] - e[0] not in (1, n - 1))


def _dissection_intervals(seq):
    """For a tree whose leaves are the sides (j, j+1), j = 1..L, in depth-first order, return the
    leaf interval [a, b] of each non-root internal node (it gives the diagonal (a, b + 1))."""
    out = []
    stack = []  # [remaining children, first leaf, last leaf]
    leaf = 0
    for c in seq:
        c = int(c)
        if c > 0:
            stack.append([c, -1, -1])
            continue
        leaf += 1
        a = b = leaf
        while stack:
            top = stack[-1]
            if top[1] < 0:
                top[1] = a
            top[2] = b
            top[0] -= 1
            if top[0] > 0:
                break
            a, b = top[1], top[2]
            stack.pop()
            if stack:
                out.append((a, b))
    return out, leaf


def dissection_degrees(seq):
    """Degrees of the dissection of P_n whose dual tree (rooted at side (n, 1)) has Lukasiewicz
    sequence `seq`; n = number of leaves + 1."""
    intervals, L = _dissection_intervals(seq)
    n = L + 1
    deg = np.zeros(n + 1, dtype=np.int64)
    for a, b in intervals:
        deg[a] += 1
        deg[b + 1] += 1
    return deg


def dissection_edges(seq):
    """Diagonals (a, b) of the dissection coded by the dual tree `seq`, sorted."""
    intervals, L = _dissection_intervals(seq)
    return sorted((a, b + 1) for a, b in intervals)


def stacked_degrees(seq, d):
    """Degrees (numbers of edges) of the stacked triangulation of dimension d whose subdivision
    history is the (d+1)-ary tree with Lukasiewicz sequence `seq`.

    The initial simplex has vertices 0..d. Visiting the tree in depth-first order, an internal
    node subdivides its simplex: a new vertex is joined to the d + 1 vertices of the simplex, which
    is replaced by d + 1 smaller simplices, its children (child i replaces vertex i by the new
    one). Leaves are simplices that are not subdivided. Iterative, so that deep trees are fine."""
    seq = np.asarray(seq)
    m = int(np.sum(seq > 0))
    deg = np.zeros(m + d + 1, dtype=np.int64)
    deg[: d + 1] = d  # the initial simplex is a complete graph on d + 1 vertices
    nextv = d + 1
    stack = [list(range(d + 1))]  # simplices still to visit, the next one on top
    for c in seq:
        simplex = stack.pop()
        if c == 0:
            continue
        v = nextv
        nextv += 1
        deg[v] = d + 1
        for u in simplex:
            deg[u] += 1
        for i in reversed(range(d + 1)):  # reversed: child 0 is visited first
            child = list(simplex)
            child[i] = v
            stack.append(child)
    return deg

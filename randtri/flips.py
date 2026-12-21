"""The flip chain on triangulations of a convex polygon."""
import numpy as np


class FlipChain:
    """Triangulation of P_n stored by adjacency sets; vertices 0..n-1."""

    def __init__(self, n, start="fan", rng=None):
        self.n = n
        self.rng = np.random.default_rng(rng)
        self.adj = [set() for _ in range(n)]
        for i in range(n):
            self._add(i, (i + 1) % n)
        self.diagonals = []
        self.index = {}
        if start == "fan":
            for j in range(2, n - 1):
                self._add_diag(0, j)
        else:
            raise ValueError(start)

    def _add(self, a, b):
        self.adj[a].add(b)
        self.adj[b].add(a)

    def _add_diag(self, a, b):
        self._add(a, b)
        e = (min(a, b), max(a, b))
        self.index[e] = len(self.diagonals)
        self.diagonals.append(e)

    def _remove_diag(self, e):
        a, b = e
        self.adj[a].discard(b)
        self.adj[b].discard(a)
        i = self.index.pop(e)
        last = self.diagonals.pop()
        if i < len(self.diagonals):
            self.diagonals[i] = last
            self.index[last] = i

    def flip(self):
        """Flip a uniformly chosen diagonal. In a triangulation of a convex polygon every triangle
        is a face, so the two endpoints of a diagonal have exactly two common neighbours: the
        apexes of the two triangles containing it."""
        e = self.diagonals[self.rng.integers(len(self.diagonals))]
        a, b = e
        c, d = tuple(self.adj[a] & self.adj[b])
        self._remove_diag(e)
        self._add_diag(c, d)

    def degrees(self):
        """Number of diagonals at each vertex."""
        return np.array([len(s) - 2 for s in self.adj])

    def max_degree(self):
        """Largest number of diagonals at a vertex."""
        return max(len(s) for s in self.adj) - 2

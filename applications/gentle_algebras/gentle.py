"""Random gentle algebras, coded by gluing squares with alternating black and white corners (working notes, chapter G).

An algebra with N points is a set of lines on 2N corners. The corners 2v and 2v+1 belong to the point v.
A line x1, x2, ... is a maximal non-zero path: it goes through the points x1 // 2, x2 // 2, ...
Only numpy is needed; every function runs in time O(N), up to sorting."""
from dataclasses import dataclass
from functools import cached_property

import numpy as np


@dataclass
class Gentle:
    order: np.ndarray            # the 2N corners, line after line
    start: np.ndarray            # True where a line begins

    @property
    def n_points(self):
        return len(self.order) // 2

    @cached_property
    def _next(self):
        """Next corner on the same line, or -1."""
        nxt = np.full(len(self.order), -1)
        inside = ~self.start[1:]
        nxt[self.order[:-1][inside]] = self.order[1:][inside]
        return nxt

    @cached_property
    def _threads(self):
        """Threads of zero products. From a corner x, cross the square (x ^ 1), then follow the arrow.
        Returns ({last corner: first corner}, lengths in arrows, lengths of the closed ones)."""
        step = self._next[np.arange(len(self.order)) ^ 1]
        is_first = np.ones(len(step), bool)
        is_first[step[step >= 0]] = False
        step = step.tolist()
        seen = bytearray(len(step))
        ends, lengths, closed = {}, [], []
        for x0 in np.flatnonzero(is_first).tolist():
            x, k = x0, 0
            seen[x] = 1
            while step[x] >= 0:
                x = step[x]
                seen[x] = 1
                k += 1
            ends[x] = x0
            lengths.append(k)
        if len(lengths) + sum(lengths) < len(step):
            for x in range(len(step)):
                k = 0
                while not seen[x]:
                    seen[x] = 1
                    x = step[x]
                    k += 1
                if k:
                    closed.append(k)
        return ends, lengths, closed

    @cached_property
    def lines(self):
        """Lengths of the maximal non-zero paths, in points."""
        s = np.flatnonzero(self.start)
        return np.diff(np.append(s, len(self.order)))

    @property
    def loewy_length(self):
        return int(self.lines.max())

    @property
    def global_dimension(self):
        """Longest path whose consecutive products are all zero, in arrows; infinite if one closes up."""
        _, lengths, closed = self._threads
        return float("inf") if closed else max(lengths)

    @property
    def dimension(self):
        """Dimension over the field: one idempotent per point, one element per non-zero path."""
        l = self.lines
        return int(self.n_points + (l * (l - 1) // 2).sum())

    def arrows(self):
        """Arrows, as pairs of points."""
        x = np.flatnonzero(self._next >= 0)
        return np.column_stack([x // 2, self._next[x] // 2])

    def n_components(self):
        """Number of connected components of the quiver."""
        parent = list(range(self.n_points))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        k = self.n_points
        for a, b in self.arrows().tolist():
            a, b = find(a), find(b)
            if a != b:
                parent[a] = b
                k -= 1
        return k

    def ag_invariant(self):
        """Derived invariant of Avella-Alaminos and Geiss: one pair (n, m) per boundary component of the
        surface, and one pair (0, m) per closed thread of relations. Sorted list."""
        ends, lengths, closed = self._threads
        length = dict(zip(ends.values(), lengths))
        s = np.flatnonzero(self.start)
        first = self.order[s].tolist()
        last = self.order[np.append(s[1:], len(self.order)) - 1].tolist()
        after = {f: ends[l ^ 1] for f, l in zip(first, last)}      # along a line, then back along a thread
        out, seen = [], set()
        for f in first:
            n = m = 0
            while f not in seen:
                seen.add(f)
                f = after[f]
                n += 1
                m += length[f]
            if n:
                out.append((n, m))
        return sorted(out + [(0, m) for m in closed])

    def surface(self):
        """(genus, boundary components, closed threads) for a connected algebra."""
        inv = self.ag_invariant()
        c = sum(n == 0 for n, _ in inv)
        b = len(inv) - c
        return (self.n_points + 2 - len(self.lines) - c - b) // 2, b, c


def from_lines(lines):
    order = np.array([x for l in lines for x in l])
    start = np.zeros(len(order), bool)
    start[np.cumsum([0] + [len(l) for l in lines[:-1]])] = True
    return Gentle(order, start)


def from_quadrangulation(diagonals, n):
    """Gentle tree algebra of a quadrangulation of the polygon 0..n-1 (n even), even vertices being black.
    One point per square, one arrow per diagonal: these are the iterated tilted algebras of type A."""
    nb = [[(v + 1) % n, (v - 1) % n] for v in range(n)]
    for a, b in diagonals:
        nb[a].append(b)
        nb[b].append(a)
    for v in range(n):
        nb[v].sort(key=lambda w: (w - v) % n)
    before = [{w: u for u, w in zip(l, l[1:])} for l in nb]        # neighbour just before w around v
    ident, lines = {}, []
    for b in range(0, n, 2):
        line = []
        for w in nb[b][:-1]:
            c = before[w][b]                                       # the other black vertex of the square
            k = ident.setdefault((min(b, c), max(b, c)), len(ident))
            line.append(2 * k + (b > c))
        lines.append(line)
    return from_lines(lines)


_LAW = {}


def _number_of_lines_law(n):
    """P(l lines) proportional to n!/l! C(n-1, l-1): uniform sets of lines on n labelled corners."""
    if n not in _LAW:
        l = np.arange(1, min(n, int(8 * n ** 0.5) + 30) + 1)
        lg = np.concatenate([[0.0], np.cumsum(np.log(np.arange(1, n + 1)))])
        w = lg[n - 1] - lg[l - 1] - lg[n - l] - lg[l]
        p = np.exp(w - w.max())
        _LAW[n] = l, np.cumsum(p / p.sum())
    return _LAW[n]


def random_gentle(n_points, rng, lines=None):
    """Uniform gentle algebra with labelled points, connected or not; `lines` fixes the number of maximal paths."""
    n = 2 * n_points
    if lines is None:
        l, cdf = _number_of_lines_law(n)
        lines = int(l[min(np.searchsorted(cdf, rng.random()), len(l) - 1)])
    start = np.zeros(n, bool)
    start[0] = True
    start[1 + rng.choice(n - 1, lines - 1, replace=False)] = True
    return Gentle(rng.permutation(n), start)

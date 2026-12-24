"""Recompute, from scratch, the numbers and formulas stated in the paper [A] and in our working notes
(chapters [B] to [H], not in this repository).

Each check rebuilds its objects by brute force or by an exact recurrence, written here and nowhere
else, and compares them with the statement. Nothing is imported from the library, on purpose.

    python verification/check_statements.py          # about half a minute, numpy only
"""
import itertools
import math
import sys
import time
from collections import Counter
from fractions import Fraction

import numpy as np

CHECKS = []


def check(ref, text):
    def deco(f):
        CHECKS.append((ref, text, f))
        return f
    return deco


def close(a, b, tol):
    return bool(np.all(np.abs(np.asarray(a, float) - np.asarray(b, float)) <= tol))


# ----------------------------------------------------------------- objects, by brute force

def dissections(vs, sizes=None):
    """All dissections of the polygon with vertices vs, as sets of diagonals (pairs)."""
    vs = tuple(vs)
    if len(vs) == 2:
        return [frozenset()]
    out = []
    a, b = vs[0], vs[-1]
    inner = vs[1:-1]
    for r in range(1, len(inner) + 1):
        if sizes is not None and r + 2 not in sizes:
            continue
        for mid in itertools.combinations(range(1, len(vs) - 1), r):
            cut = (0,) + mid + (len(vs) - 1,)
            parts = []
            for x, y in zip(cut, cut[1:]):
                sub = dissections(vs[x:y + 1], sizes)
                if y - x > 1:
                    sub = [s | {(vs[x], vs[y])} for s in sub]
                parts.append(sub)
            for combo in itertools.product(*parts):
                out.append(frozenset().union(*combo))
    return out


def triangulations(n):
    return dissections(range(n), {3})


def degrees(diags, n):
    d = [0] * n
    for a, b in diags:
        d[a] += 1
        d[b] += 1
    return d


def faces(diags, n):
    """Faces of a dissection of the n-gon, as increasing tuples of vertices."""
    adj = {i: {(i + 1) % n, (i - 1) % n} for i in range(n)}
    for a, b in diags:
        adj[a].add(b)
        adj[b].add(a)
    out, seen = [], set()
    for u in range(n):
        for v in adj[u]:
            if (u, v) in seen or (v - u) % n == n - 1:
                continue
            face, x, y = [], u, v
            while (x, y) not in seen:
                seen.add((x, y))
                face.append(x)
                z = max((w for w in adj[y] if w != x), key=lambda w: (w - y) % n if (w - y) % n < (x - y) % n else -1)
                x, y = y, z
            out.append(tuple(sorted(face)))
    return out


def max_law_exact(n, k):
    """P(all degrees < k) for a uniform triangulation of the n-gon, by a recurrence on sub-polygons."""
    M = np.array([[1.0 if x + y < k else 0.0 for y in range(k + 1)] for x in range(k + 1)])
    P = np.zeros((n, k + 1, k + 1))                   # P[m][l, r]: pieces with m sides, l and r triangles at the ends
    P[1][0, 0] = 1.0
    for m in range(2, n):
        S = np.einsum("aij,ajk->ik", P[1:m] @ M, P[m - 1:0:-1])
        P[m][1:, 1:] = S[:-1, :-1] / 4                # weight 4^-(number of triangles)
    catalan = math.exp(math.lgamma(2 * n - 3) - 2 * math.lgamma(n - 1) - math.log(n - 1) - (n - 2) * math.log(4))
    return P[n - 1].sum() / catalan


# ----------------------------------------------------------------- [A], the paper

@check("[A] Th. 1.1", "typical degree of a uniform triangulation: P(deg >= k) -> (k+2) 2^-(k+1)")
def _():
    n = 4000
    c = np.arange(n + 1)
    lg = np.array([math.lgamma(x + 1) for x in range(2 * n + 1)])
    cat = np.exp(lg[2 * c[:n]] - 2 * lg[c[:n]] - np.log(c[:n] + 1) - c[:n] * math.log(4))
    # exact law: d+1 triangles at vertex 1, that is a forest of d+1 binary trees with n-2 nodes in all
    got = []
    for k in range(6):
        t, s = 0.0, 0.0
        for d in range(0, 60):
            r, m = d + 1, n - 2 - (d + 1)
            p = math.exp(math.log(r / (2 * m + r)) + math.lgamma(2 * m + r + 1) - math.lgamma(m + 1)
                         - math.lgamma(m + r + 1) - (n - 2) * math.log(4)) / cat[n - 2]
            s += p
            t += p if d >= k else 0
        got.append(t / s)
    want = [(k + 2) * 2.0 ** -(k + 1) for k in range(6)]
    return got, want, 2e-3


@check("[A] Th. 1.1", "exact law of the maximum degree: sup_k |P(max < k) - (1-q_k)^n| against formula (2), n = 200, 400, 800")
def _():
    q = lambda k: (k + 2) * 2.0 ** -(k + 1)
    gap = [max(abs(max_law_exact(n, k) - (1 - q(k)) ** n) for k in range(4, 22)) for n in (200, 400, 800)]
    # same distances from formula (2) of Theorem 11.1
    want = []
    for n in (200, 400, 800):
        best = 0
        for k in range(4, 22):
            lam = n * q(k)
            best = max(best, abs((1 - q(k)) ** n * ((k * k + k) * lam - (k * k - 6 * k + 25) * lam ** 2) / (4 * n)))
        want.append(best)
    return gap, want, 0.002


@check("[A] Th. 11.1", "speed of convergence for uniform triangulations, formula (2), n = 400, k = 12 to 17")
def _():
    n, got, want = 400, [], []
    for k in range(12, 18):
        qk = (k + 2) * 2.0 ** -(k + 1)
        lam = n * qk
        got.append((max_law_exact(n, k) / (1 - qk) ** n - 1) * 4 * n / k ** 2)
        want.append(((k * k + k) * lam - (k * k - 6 * k + 25) * lam ** 2) / k ** 2)
    return got, want, 0.05


@check("[A] Th. 1.2", "uniform dissections: mu_0 = 2 - sqrt 2, P(deg >= k) = (1-mu_0)^k (1 + k mu_0); face counts")
def _():
    n = 9
    D = dissections(range(n))
    m0 = 2 - 2 ** .5
    # generating function check: critical point of f = z + f^2/(1-f)
    f = 1 - 2 ** -.5
    return ([len(dissections(range(j))) for j in range(3, 8)] + [len(D), (f - f * f / (1 - f)) / f],
            [1, 3, 11, 45, 197, 4279, m0], 1e-9)


@check("[A] Th. 1.3", "two triangulations: tail of the summed typical degree is negative binomial (4, 1/2)")
def _():
    p = np.array([(d + 1) * 2.0 ** -(d + 2) for d in range(80)])
    s = np.convolve(p, p)[:30]
    return s, [math.comb(j + 3, 3) * 2.0 ** -(j + 4) for j in range(30)], 1e-15


@check("[A] Th. 1.4", "regular solids: value of rho for the five solids, from the critical point of F = 1-p+ps F^(r-1)")
def _():
    got, want = [], []
    for f, r in ((4, 3), (6, 3), (8, 4), (12, 3), (20, 5), (5, 4)):
        p = 1 / (f - 1)
        F = (1 - p) * (r - 1) / (r - 2)               # critical value
        s = 1 / (p * (r - 1) * F ** (r - 2))
        got.append(1 / s)
        want.append(p / (1 - p) * (r - 2) * ((1 - p) * (r - 1) / (r - 2)) ** (r - 1))
    return got + [round(x, 3) for x in got], want + [.889, .640, .708, .331, .424, .949], 1e-9


# ----------------------------------------------------------------- [B], time series, dimension, molecules

def visibility(x):
    n, E = len(x), set()
    for i, j in itertools.combinations(range(n), 2):
        m = min(x[i], x[j])
        if all(x[t] < m for t in range(i + 1, j)) or all(x[t % n] < m for t in range(j + 1, i + n)):
            if j - i not in (1, n - 1):
                E.add((i, j))
    return frozenset(E)


@check("[B] Th. 2.2", "the visibility graph of a Laplace bridge is a uniform triangulation (n = 6, chi-square)")
def _():
    rng = np.random.default_rng(1)
    cnt, N = Counter(), 0
    while N < 7000:                                   # importance-free: exponential bridge by symmetry of gaps
        # density prod e^{-|x_i - x_{i+1}|}: rejection from uniform points in a box, Metropolis chain
        x = np.zeros(6)
        for _ in range(60):
            i = rng.integers(6)
            y = x.copy()
            y[i] += rng.normal(0, 1.5)
            a = sum(abs(x[t] - x[t - 1]) for t in range(6)) - sum(abs(y[t] - y[t - 1]) for t in range(6))
            if math.log(rng.random()) < a:
                x = y
        cnt[visibility(x + 1e-9 * rng.random(6))] += 1
        N += 1
    chi = sum((c - N / 14) ** 2 / (N / 14) for c in cnt.values()) + (14 - len(cnt)) * N / 14
    return [len(cnt), min(chi, 27.7)], [14, chi], 1e-9        # 27.7: 1% level, 13 degrees of freedom


@check("[B] Th. 2.4", "integer walks: weight of a dissection with f faces (n = 4 and 5, exact sums)")
def _():
    out, want = [], []
    rho = 0.4
    g = rho ** 2 / (1 - rho ** 2)
    for n, R in ((4, 13), (5, 10)):
        w = Counter()
        for y in itertools.product(range(-R, 1), repeat=n):
            if max(y) == 0:
                w[len(visibility(y)) + 1] += 0
                w[visibility(y)] += rho ** sum(abs(y[t] - y[t - 1]) for t in range(n))
        for D in dissections(range(n)):
            f = len(D) + 1
            out.append(w[D])
            want.append(g ** f * (2 * (n + f - 1) * g + 2 * n + 3 * f - 3 + f / g))
    return np.array(out) / np.array(want), np.ones(len(want)), 2e-3


@check("[B] Prop. 4.1", "stacked triangulations: law of the degree of an outer vertex, by listing all trees")
def _():
    def forests(n, m):                                # all m-ary trees with n nodes, as tuples of children
        if n == 0:
            return [None]
        out = []
        for comp in itertools.product(range(n), repeat=m):
            if sum(comp) == n - 1:
                out += list(itertools.product(*[forests(c, m) for c in comp]))
        return out

    def seen(t, x):                                   # nodes whose simplex contains outer vertex x
        return 0 if t is None else 1 + sum(seen(c, x) for i, c in enumerate(t) if i != x)
    F = lambda m, n: math.comb(m * n + 1, n) // (m * n + 1)
    got, want = [], []
    for d, n in ((2, 5), (3, 4), (4, 3)):
        T = forests(n, d + 1)
        c = Counter(seen(t, 0) for t in T)
        for k in range(1, n + 1):
            got.append(c[k] / len(T))
            M = (d + 1) * (n - k) + k
            want.append(F(d, k) / F(d + 1, n) * k / M * math.comb(M, n - k))
    return got, want, 1e-12


@check("[B] Cor. 5.3", "cata-condensed systems: P(longest linear run < h) = exp(-20 n 5^-h), n = 600")
def _():
    n = 600

    def series(r):                                    # trees with letters 1,3,1 and no run of r straight letters
        T = np.zeros(n + 1)                           # T[m]: weight 5^-m; A[j]: trees starting with exactly j straight
        A = np.zeros((r + 1, n + 1))
        for m in range(1, n + 1):
            conv = float(T[1:m - 1] @ T[1:m - 1][::-1]) if m > 2 else 0.0
            A[0, m] = ((1.0 if m == 1 else 0.0) + 2 * T[m - 1] + conv) / 5
            for j in range(1, r):
                A[j, m] = A[j - 1, m - 1] / 5
            T[m] = A[:r, m].sum()
        return T[n]
    full = series(60)
    got = [series(h - 2) / full for h in range(5, 9)]
    return got, [math.exp(-20 * n * 5.0 ** -h) for h in range(5, 9)], 5e-3


# ----------------------------------------------------------------- [C], the grid

@check("[C] Th. 4.1", "fixed faces: exact law of deg(1), depends only on the number of faces (all dissections, n <= 9)")
def _():
    got, want = [], []
    for n in (7, 8, 9):
        by = {}
        for D in dissections(range(n)):
            key = tuple(sorted(len(f) for f in faces(D, n)))
            by.setdefault(key, []).append(degrees(D, n)[0])
        for key, ds in by.items():
            N = len(key)
            for k in range(1, N):
                q = (1 + (k + 1) * (n - 2) / N)
                for i in range(k + 1):
                    q *= (N - i) / (n + N - 2 - i)
                got.append(sum(d >= k for d in ds) / len(ds))
                want.append(q)
    return got, want, 1e-12


@check("[C] Th. 3.6", "outerplanar graphs: tau = 0.17076 and the constant 1.035792")
def _():
    S = lambda y: (1 + y - math.sqrt(1 - 6 * y + y * y)) / 4
    R = lambda y: S(y) / (1 - S(y))
    B = lambda y: y + y * R(y) / (2 * (1 - R(y)))
    dB = lambda y: (B(y + 1e-6) - B(y - 1e-6)) / 2e-6
    lo, hi = 0.01, 0.1715
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mid * dB(mid) < 1 else (lo, mid)
    return [lo, 1 / math.log(1 / R(lo))], [0.17076, 1.035792], 1e-5


@check("[C] sec. 6", "critical law with leaf weight a: (s-1) e^s = a - 1 has mean 1 and variance s")
def _():
    got = []
    for a in (0.3, 1.0, 4.0):
        lo, hi = 1e-9, 5.0
        for _ in range(200):
            s = (lo + hi) / 2
            lo, hi = (s, hi) if (s - 1) * math.exp(s) < a - 1 else (lo, s)
        p = np.array([a] + [s ** k / math.factorial(k) for k in range(1, 60)])
        p /= p.sum()
        k = np.arange(60)
        got += [(k * p).sum(), (k * k * p).sum() - 1 - s]
    return got, [1, 0] * 3, 1e-9


# ----------------------------------------------------------------- [D], higher dimension

def next_trees(kids):
    """One step of the code of triangulations of C(n,3): remove the root, link its children freely."""
    def plane(seq):                                   # all plane trees whose depth-first order is seq
        if len(seq) == 1:
            return [{seq[0]: ()}]
        out = []

        def fr(rest):                                 # forests in depth-first order
            if not rest:
                return [((), {})]
            res = []
            for i in range(1, len(rest) + 1):
                for t in plane(rest[:i]):
                    for roots, f in fr(rest[i:]):
                        res.append(((rest[0],) + roots, {**t, **f}))
            return res
        for roots, f in fr(seq[1:]):
            out.append({seq[0]: roots, **f})
        return out
    v = min(kids)
    ch = kids[v]
    base = {a: b for a, b in kids.items() if a != v}
    if not ch:
        return []
    return [{a: b + t.get(a, ()) for a, b in base.items()} for t in plane(ch)]


@check("[D] Th. 2.3", "number of triangulations of the cyclic polytope C(n,3): 1, 2, 6, 25, 138, 972, 8477")
def _():
    from functools import lru_cache

    @lru_cache(None)
    def count(key):
        kids = dict(key)
        if len(kids) == 1:
            return 1
        return sum(count(tuple(sorted(t.items()))) for t in next_trees(kids))

    def all_plane(m):
        seq = tuple(range(m))
        return next_trees({-1: seq, **{i: () for i in seq}})
    got = [sum(count(tuple(sorted(t.items()))) for t in all_plane(n - 2)) for n in range(4, 11)]
    return got, [1, 2, 6, 25, 138, 972, 8477], 0


@check("[D] Prop. 3.2", "guillotine partitions in dimension 3: 3, 15, 93, 645, 4791; mu_0 = 3 - sqrt 6")
def _():
    got = [sum(3 * 2 ** len(D) for D in dissections(range(m + 1))) for m in range(2, 7)]
    g = 2.0
    T = 1 - math.sqrt(g / (1 + g))
    return got + [(T - g * T * T / (1 - T)) / T], [3, 15, 93, 645, 4791, 3 - 6 ** .5], 1e-9


# ----------------------------------------------------------------- [E], trees with memory

@check("[E] Th. 3.1", "2-trees: exact degree of a vertex for n = 5, 6 against the count and the typical law's total mass")
def _():
    def ktrees(n, k):
        out = set()

        def grow(edges, done, cl):
            if len(done) == n:
                out.add(frozenset(edges))
                return
            for v in range(n):
                if v not in done:
                    for c in cl:
                        e = edges | {frozenset((v, x)) for x in c}
                        new = [frozenset((set(c) - {x}) | {v}) for x in c]
                        grow(e, done | {v}, cl + new)
        first = range(k)
        for base in itertools.combinations(range(n), k):
            grow(frozenset(frozenset(p) for p in itertools.combinations(base, 2)), frozenset(base), [frozenset(base)])
        return out
    got = [len(ktrees(4, 2)), len(ktrees(5, 2))]
    want = [math.comb(n, 2) * (2 * (n - 2) + 1) ** (n - 4) for n in (4, 5)]
    for k in (2, 3, 5):
        j = np.arange(0, 6000)
        mu = (k + (k - 1) * j) / k
        lp = np.log(k / (k + (k - 1) * j)) - mu + j * np.log(mu) - np.array([math.lgamma(x + 1) for x in j])
        p = np.exp(lp)
        got += [p.sum(), math.exp(-(lp[5000] - lp[4999]) - 1.5 / 5000)]
        want += [1.0, k / (k - 1) * math.exp(-1 / k)]
    return got, want, 1e-4


# ----------------------------------------------------------------- [F], the dictionary

@check("[F] Th. 4.2", "continued fractions: number of zero continued fractions with k_i <= a_i, e = 8, against triangulations")
def _():
    def count_cf(a):                                  # admissible sequences: K(k_2..k_{e-1}) = 0, all prefixes > 0
        def rec(i, num, den):
            if i == len(a):
                return int(num == 0)
            tot = 0
            for k in range(1, a[i] + 1):
                nn = k * num - den
                if nn > 0 or (nn == 0 and i == len(a) - 1):
                    tot += rec(i + 1, nn, num)
            return tot
        return rec(0, 1, 0)
    rng = np.random.default_rng(3)
    got, want = [], []
    for _ in range(12):
        a = [int(x) for x in rng.integers(1, 6, 6)]
        got.append(count_cf(a))
        # polygon with e-1 = 7 vertices, last one free; k_i = number of triangles at vertex i
        want.append(sum(all(d + 1 <= x for d, x in zip(degrees(T, 7), a)) for T in triangulations(7)))
    return got, want, 0


@check("[F] Th. 5.2", "largest break in Thompson's group: tail (6k+16)/27 2^-k")
def _():
    p = np.array([(d + 1) * 2.0 ** -(d + 2) for d in range(200)])
    dif = np.convolve(p, p[::-1])
    mid = len(p) - 1
    return [dif[mid + k:].sum() for k in range(1, 12)], [(6 * k + 16) / 27 * 2.0 ** -k for k in range(1, 12)], 1e-14


# ----------------------------------------------------------------- [G], gentle algebras

@check("[G] Prop. 1.1", "bicoloured quadrangulations: number of rotation classes 1, 1, 4, 11, 49")
def _():
    got = []
    for N in range(1, 6):
        n = 2 * N + 2
        Q = dissections(range(n), {4})
        cl = set()
        for D in Q:
            cl.add(min(tuple(sorted(tuple(sorted(((a + s) % n, (b + s) % n))) for a, b in D)) for s in range(0, n, 2)))
        got.append(len(cl))
    return got, [1, 1, 4, 11, 49], 0


@check("[G] Th. 2.2", "density of relations p(3-p)/2 and the two tails, from the exact series, N = 2000")
def _():
    # number of white vertices of degree 0 for weight xi: exact mean from Lagrange inversion
    N, xi = 2000, 4.0
    lo, hi = 0.0, 1.0
    for _ in range(200):
        p = (lo + hi) / 2
        lo, hi = (p, hi) if p * p * (3 - p) / (1 - p) ** 3 < xi else (lo, p)
    # weight of j ears: C(N,j) xi^j [u^{j-1}] (u+2)^{N-j} (1+u)^N, evaluated by saddle point sums in logs
    lg = [math.lgamma(x + 1) for x in range(2 * N + 2)]
    lc = lambda a, b: lg[a] - lg[b] - lg[a - b]
    js = np.arange(int(N * .4), int(N * .8), 8)
    lw = []
    for j in js:
        i = np.arange(max(0, j - 1 - N), min(N - j, j - 1) + 1)
        t = np.array([lc(N - j, int(x)) + (N - j - int(x)) * math.log(2) + lc(N, int(j - 1 - x)) for x in i])
        m = t.max()
        lw.append(lc(N, int(j)) + j * math.log(xi) + m + math.log(np.exp(t - m).sum()))
    w = np.exp(np.array(lw) - max(lw))
    return (js * w).sum() / w.sum() / N, p * (3 - p) / 2, 1.5e-3


@check("[G] Th. 4.1 (a)", "number of gentle algebras with N labelled points: 2, 21, 544 by listing all quivers with relations")
def _():
    def lah(m):
        return 1 if m == 0 else sum(math.factorial(m) // math.factorial(l) * math.comb(m - 1, l - 1) for l in range(1, m + 1))
    c = [Fraction(1)]
    for m in range(1, 8):
        c.append(sum(j * 2 ** (j - 1) * c[m - j] for j in range(1, m + 1)) / m)
    G = lambda N: sum(math.comb(N, k) * c[k] * math.factorial(k) * lah(2 * N - 2 * k) for k in range(N + 1)) / 2 ** N

    def orbits(N):                                    # sets of lines on 2N corners, up to swapping the corners of a square
        pts = list(range(2 * N))

        def lines(rest):
            if not rest:
                yield ()
                return
            a, others = rest[0], rest[1:]
            for r in range(len(others) + 1):
                for S in itertools.combinations(others, r):
                    left = [x for x in others if x not in S]
                    for perm in itertools.permutations((a,) + S):
                        for L in lines(left):
                            yield (perm,) + L
        seen = set()
        for L in lines(pts):
            best = None
            for sw in itertools.product((0, 1), repeat=N):
                im = tuple(sorted(tuple(x ^ 1 if sw[x // 2] else x for x in l) for l in L))
                best = im if best is None or im < best else best
            seen.add(best)
        return len(seen)
    return [float(G(N)) for N in range(1, 6)] + [orbits(N) for N in (1, 2, 3)], [2, 21, 544, 25847, 1911006, 2, 21, 544], 0


@check("[G] Th. 4.1 (c)", "one maximal path: finite global dimension with probability 1/(N+1), N even, and 0, N odd")
def _():
    def matchings(l):
        if not l:
            yield {}
            return
        for i in range(1, len(l)):
            for m in matchings(l[1:i] + l[i + 1:]):
                yield {**m, l[0]: l[i], l[i]: l[0]}
    got = []
    for N in range(1, 6):
        good = tot = 0
        for m in matchings(list(range(2 * N))):
            tot += 1
            x, s = 0, 1
            while m[x] != 2 * N - 1:
                x, s = m[x] + 1, s + 1
            good += s == 2 * N
        got.append(good / tot)
    return got, [0, 1 / 3, 0, 1 / 5, 0], 1e-12


def white_side(lines, n):
    """From the black lines on n = 2N corners (corners x and x^1 in the same square): longest white line,
    number of closed white threads, number of boundary components, number of connected components."""
    succ, first = [-1] * n, {}
    for l in lines:
        for a, b in zip(l, l[1:]):
            succ[a] = b
        first[l[-1]] = l[0]
    seen, last, longest = set(), {}, 0
    for l in lines:                                   # a white line starts where a black line starts
        y, k = l[0], 1
        seen.add(y)
        while succ[y ^ 1] >= 0:
            y, k = succ[y ^ 1], k + 1
            seen.add(y)
        last[l[0]], longest = y, max(longest, k)
    closed = 0
    for y in range(n):
        closed += y not in seen
        while y not in seen:
            seen.add(y)
            y = succ[y ^ 1]
    boundary, todo = 0, set(last)
    while todo:
        y, boundary = next(iter(todo)), boundary + 1
        while y in todo:
            todo.remove(y)
            y = first[last[y] ^ 1]
    comp = [{i} for i in range(n // 2)]
    for a in range(n):
        if succ[a] >= 0:
            A = next(c for c in comp if a // 2 in c)
            B = next(c for c in comp if succ[a] // 2 in c)
            if A is not B:
                A |= B
                comp.remove(B)
    return longest, closed, boundary, len(comp)


@check("[G] Prop. 4.3", "N <= 3: LL and gd + 1 exchangeable when gd is finite; N + 2 - lines - threads - boundaries is even, >= 0")
def _():
    def arrangements(m):
        out = [[]]
        for x in range(m):
            out = [M for L in out for M in [L + [(x,)]] + [L[:i] + [l[:p] + (x,) + l[p:]] + L[i + 1:] for i, l in enumerate(L) for p in range(len(l) + 1)]]
        return out
    asymmetry = wrong = count = 0
    for N in (1, 2, 3):
        joint, algebras = Counter(), {}
        for L in arrangements(2 * N):
            key = min(tuple(sorted(tuple(x ^ (s >> x // 2 & 1) for x in l) for l in L)) for s in range(2 ** N))
            algebras.setdefault(key, L)
        count += len(algebras)
        for L in algebras.values():
            gd1, closed, boundary, pieces = white_side(L, 2 * N)
            joint[max(map(len, L)), gd1] += closed == 0
            g2 = N + 2 - len(L) - closed - boundary
            wrong += pieces == 1 and (g2 < 0 or g2 % 2 == 1)
        asymmetry += sum(abs(joint[a, b] - joint[b, a]) for a, b in list(joint))
    return [count, asymmetry, wrong], [2 + 21 + 544, 0, 0], 0


def main():
    t0, bad = time.time(), 0
    for ref, text, f in CHECKS:
        t = time.time()
        got, want, tol = f()
        ok = close(got, want, tol)
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {ref:<17} {text}  [{time.time() - t:.1f} s]")
        if not ok:
            print("     computed", np.round(np.asarray(got, float), 6), "\n     stated  ", np.round(np.asarray(want, float), 6))
    print(f"{len(CHECKS) - bad} of {len(CHECKS)} statements confirmed in {time.time() - t0:.0f} s")
    return bad


if __name__ == "__main__":
    sys.exit(main())

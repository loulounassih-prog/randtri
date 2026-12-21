import numpy as np
import randtri as rt
from randtri.structures import triangulation_edges, dissection_edges


def all_lukasiewicz(M):
    """All Lukasiewicz sequences of plane trees with M vertices."""
    out = []
    def rec(prefix, s):
        if len(prefix) == M:
            if s == -1:
                out.append(tuple(prefix))
            return
        for c in range(0, M):
            ns = s + c - 1
            if ns < 0 and len(prefix) + 1 < M:
                continue
            rec(prefix + [c], ns)
    rec([], 0)
    return out


def degrees_from_edges(n, diags):
    deg = np.zeros(n + 1, dtype=int)
    for a, b in diags:
        deg[a] += 1
        deg[b] += 1
    return deg


def test_catalan_bijection_and_degree_formula():
    for n in range(4, 9):
        seqs = all_lukasiewicz(n - 1)
        cat = [1, 1, 2, 5, 14, 42, 132, 429][n - 2]
        assert len(seqs) == cat
        tris = set()
        for s in seqs:
            diags = triangulation_edges(np.array(s))
            assert len(diags) == n - 3
            tris.add(tuple(diags))
            d1 = rt.triangulation_degrees(np.array(s))
            d2 = degrees_from_edges(n, diags)
            assert (d1[1:] == d2[1:]).all()
        assert len(tris) == cat  # injective, hence bijective


def test_size_sampler_uniform_small():
    rng = np.random.default_rng(0)
    mu = rt.geometric()
    counts = {}
    R = 14000
    for _ in range(R):
        s = tuple(rt.sample_size_conditioned(mu, 5, rng))
        counts[s] = counts.get(s, 0) + 1
    assert len(counts) == 14
    assert max(abs(v / R - 1 / 14) for v in counts.values()) < 0.01


def test_dissections_small():
    rng = np.random.default_rng(1)
    mu = rt.dissection_uniform()
    counts = {}
    R = 11000
    for _ in range(R):
        s = rt.sample_leaf_conditioned(mu, 4, rng)  # pentagon: 4 leaves
        key = tuple(dissection_edges(s))
        counts[key] = counts.get(key, 0) + 1
    assert len(counts) == 11
    assert max(abs(v / R - 1 / 11) for v in counts.values()) < 0.012


def test_quadrangulations_small():
    rng = np.random.default_rng(2)
    mu = rt.p_angulation(4)
    counts = {}
    for _ in range(6000):
        s = rt.sample_leaf_conditioned(mu, 7, rng)  # octagon
        counts[tuple(dissection_edges(s))] = counts.get(tuple(dissection_edges(s)), 0) + 1
    assert len(counts) == 12


def test_typical_law_dissection():
    rng = np.random.default_rng(3)
    mu = rt.dissection_uniform()
    degs = []
    for _ in range(60):
        s = rt.sample_leaf_conditioned(mu, 3000, rng)
        degs.append(rt.dissection_degrees(s)[2:-1])
    d = np.concatenate(degs)
    tail = rt.typical_tail_dissection(mu[0], 20)
    for k in range(1, 7):
        assert abs((d >= k).mean() - tail[k]) < 0.01


def test_typical_law_triangulation():
    rng = np.random.default_rng(4)
    mu = rt.power_law(4.5)
    degs = []
    for _ in range(40):
        s = rt.sample_size_conditioned(mu, 3000, rng)
        degs.append(rt.triangulation_degrees(s)[2:-1])
    d = np.concatenate(degs)
    q = rt.typical_tail_triangulation(mu, 50)
    for k in range(1, 8):
        assert abs((d >= k).mean() - q[k]) < 0.012


def test_tails_consistency():
    q_tri = rt.typical_tail_triangulation(rt.geometric(), 30)
    q_dis = rt.typical_tail_dissection(0.5, 30)
    k = np.arange(31)
    gamma = (k + 2) * 0.5 ** (k + 1)
    assert np.allclose(q_tri, gamma, atol=1e-12)
    assert np.allclose(q_dis, gamma, atol=1e-12)


def test_dp_against_enumeration():
    for n in range(5, 9):
        seqs = all_lukasiewicz(n - 1)
        maxdeg = [rt.triangulation_degrees(np.array(s))[1:].max() for s in seqs]
        law = rt.exact_max_degree_law(n, n - 3)[n]
        for K in range(n - 2):
            emp = np.mean([m <= K for m in maxdeg])
            assert abs(law[K] - emp) < 1e-9


def test_stacked_degrees_sum():
    rng = np.random.default_rng(5)
    for d in (2, 3):
        s = rt.sample_stacked_tree(d, 200, rng)
        deg = rt.stacked_degrees(s, d)
        m = 200
        edges = d * (d + 1) // 2 + m * (d + 1)
        assert deg.sum() == 2 * edges


def test_flip_chain_keeps_triangulation():
    ch = rt.FlipChain(30, rng=6)
    for _ in range(2000):
        ch.flip()
    assert len(ch.diagonals) == 27
    assert ch.degrees().sum() == 2 * 27


def all_leaf_lukasiewicz(L, maxc):
    """All Lukasiewicz sequences of plane trees with L leaves, no vertex with one child, and at most
    maxc children per vertex (dual trees of the dissections of the (L+1)-gon)."""
    out = []
    def rec(prefix, s, leaves):
        if s == -1:
            if leaves == L:
                out.append(tuple(prefix))
            return
        if leaves + s + 1 > L:  # each of the s + 1 open subtrees still needs a leaf
            return
        for c in [0] + list(range(2, maxc + 1)):
            rec(prefix + [c], s + c - 1, leaves + (c == 0))
    rec([], 0, 0)
    return out


def test_leaf_sampler_general_law_matches_exact_weights():
    """The general path of sample_leaf_conditioned (a law that is neither constant nor geometric):
    on the hexagon, each dissection must have probability proportional to the product of mu over
    the internal vertices of its dual tree."""
    mu = np.array([0.55, 0.0, 0.3, 0.1, 0.05])
    L = 5
    seqs = all_leaf_lukasiewicz(L, 4)
    # 45 dissections of the hexagon (little Schroeder number), minus the hexagon itself, which needs
    # a vertex with 5 children and has weight 0 here
    assert len(seqs) == 44 and len(all_leaf_lukasiewicz(L, 5)) == 45
    w = np.array([np.prod([mu[c] for c in s if c > 0]) for s in seqs])
    p = dict(zip(seqs, w / w.sum()))
    rng = np.random.default_rng(7)
    R = 40000
    counts = {}
    for _ in range(R):
        s = tuple(int(c) for c in rt.sample_leaf_conditioned(mu, L, rng))
        counts[s] = counts.get(s, 0) + 1
    assert set(counts) <= set(seqs)
    chi2 = sum((counts.get(s, 0) - R * p[s]) ** 2 / (R * p[s]) for s in seqs)
    assert chi2 < 85  # 43 degrees of freedom: exceeded with probability below 0.001


def test_typical_law_pairs():
    """Summed degree of two independent uniform triangulations: negative binomial (4, 1/2)."""
    rng = np.random.default_rng(8)
    mu = rt.geometric()
    sums = []
    for _ in range(30):
        d1 = rt.triangulation_degrees(rt.sample_size_conditioned(mu, 3000, rng))
        d2 = rt.triangulation_degrees(rt.sample_size_conditioned(mu, 3000, rng))
        sums.append((d1 + d2)[2:-1])
    x = np.concatenate(sums)
    tail = rt.typical_tail_pairs(30)
    for k in range(0, 10):
        assert abs((x >= k).mean() - tail[k]) < 0.01

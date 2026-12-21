# randtri

[![tests](https://github.com/loulounassih-prog/randtri/actions/workflows/tests.yml/badge.svg)](https://github.com/loulounassih-prog/randtri/actions/workflows/tests.yml)

Exact samplers and extremal statistics for random **triangulations**, **dissections** and **stacked triangulations** of a convex polygon, built on their coding by conditioned Bienaymé–Galton–Watson (BGW) trees.

It is the companion code of a paper in preparation, *The maximum degree of random triangulations and dissections: a probabilistic approach* (G. Lasorne, E. Nassih, M. Robert). Its main use is to check, at sizes up to $n = 10^5$ and beyond, the statement studied there:

> in all these models, the maximum vertex degree behaves like the maximum of $n$ independent copies of an explicit typical degree.

![max degree](docs/figures/max_degree.png)

*Law of the maximum degree over 2,000 samples of size $n = 2001$ (bars), against the maximum of $n$ independent typical degrees (red). Reproduced by `examples/figure_max_degree.py`.*

## Status of the statements

| model | typical degree $Y$, $\mathbb P(Y \ge k)$ | status |
|---|---|---|
| uniform triangulation | $(k+2)\,2^{-(k+1)}$ | known (Gao and Wormald, 2000); new probabilistic proof in the paper draft |
| triangulation whose blue tree is BGW($\mu$) conditioned on its size | `typical_tail_triangulation(mu)` | proved in the paper draft |
| Boltzmann dissection, dual tree BGW($\mu$) with $\mu_1 = 0$ | $(1-\mu_0)^k (1 + k\mu_0)$ | proved in the paper draft |
| two independent uniform triangulations, summed degree | negative binomial $(4, 1/2)$ | proof sketched |
| stacked triangulation in dimension $d$ | `typical_tail_stacked(d)` | conjecture: the simulations agree in shape, less closely than for the proved cases at $n = 2001$ |

## Does this exist already?

Partly, and the library does not claim otherwise:
- **Sampling a uniform triangulation** of a polygon is classical: triangulations are in bijection with binary trees, which linear-time algorithms generate uniformly (Atkinson and Sack, 1992; see the survey of Mäkinen, 1998).
- **Random planar maps**, a different family (triangulations of the sphere, polyhedra, and more), have dedicated samplers, such as [PlanarMap](https://www.lix.polytechnique.fr/~schaeffe/PagesWeb/PlanarMap/index-en.html) (G. Schaeffer, in C) and [Randgeom](https://hef.ru.nl/~tbudd/software/) (T. Budd).
- **The maximum degree of uniform triangulations** has a known limit law (Gao and Wormald, 2000).

What `randtri` adds is the toolbox for the non-uniform models of the paper: exact samplers for BGW trees conditioned on their size or on their number of leaves, for any offspring law; the degrees of the polygon read from the tree in linear time; the typical degree laws and the predictions for the maximum; the exact law of the maximum by dynamic programming; and the flip chain. We know of no other package that gathers them.

## Install

```bash
pip install -e .             # numpy only
pip install -e ".[test]"     # + pytest
pip install -e ".[plot]"     # + matplotlib, for the figure
pytest -q                    # 12 tests, offline, about 10 seconds
```

## Quick start

```python
import numpy as np
import randtri as rt

rng = np.random.default_rng(0)
n = 10_001

# a uniform triangulation of the n-gon: its blue tree is a geometric BGW tree with n - 1 vertices
seq = rt.sample_size_conditioned(rt.geometric(), n - 1, rng)
deg = rt.triangulation_degrees(seq)            # deg[i] = number of diagonals at vertex i
print(deg[1:].max())

# prediction: P(Delta < k) ~ (1 - (k+2) 2^-(k+1))^n
q = rt.typical_tail_triangulation(rt.geometric())
print(rt.expected_max(q, n))

# a uniform dissection of the n-gon: dual tree conditioned on n - 1 leaves
seq = rt.sample_leaf_conditioned(rt.dissection_uniform(), n - 1, rng)
print(rt.dissection_degrees(seq)[1:].max(), rt.expected_max(rt.typical_tail_dissection(2 - 2**0.5), n))
```

## What is inside

| module | content |
|---|---|
| `laws` | offspring distributions: geometric (uniform triangulations), Poisson, binary, critical power laws, uniform dissections, $p$-angulations, $(d+1)$-ary trees; laws with infinite support are truncated far in the tail |
| `sampling` | exact samplers from the cyclic lemma: trees conditioned on their size (multinomial counts and rejection), trees conditioned on their number of leaves (cut into *units*, negative binomial counts and uniform compositions), uniform $(d+1)$-ary trees |
| `structures` | from a Łukasiewicz sequence to the triangulation (blue tree), the dissection (dual tree) or the stacked triangulation, with all vertex degrees |
| `theory` | typical degree laws and predictions: $\mathbb P(\Delta_n < k) \approx (1 - q_k)^n$, expected maximum, probability that the maximum is unique |
| `dp` | exact law of the maximum degree for triangulations weighted by their vertex degrees, by dynamic programming |
| `flips` | the flip chain on triangulations |

## Reproducing the experiments

```bash
python examples/max_degree.py          # five models: simulated maximum vs prediction (about 10 s)
python examples/exact_law.py           # exact law by dynamic programming vs Gao-Wormald (about 1 min)
python examples/flip_dynamics.py       # maximum degree along the flip chain from the fan (1 s)
python examples/figure_max_degree.py   # the figure above (about 20 s)
```

A result worth highlighting: for two independent uniform triangulations of the $n$-gon, the expected maximum summed degree, which controls a classical bound on the flip distance between them, is predicted to be $17.89$ for $n = 950$ and $22.76$ for $n = 15\,000$. Chu and Cleary (2015) observed $17.8$ and $22.75$ in simulations.

## How the results are checked

The tests (`tests/test_randtri.py`) compare the samplers and formulas with exact answers:
- the coding: on all trees with up to 7 vertices, the blue tree gives every triangulation exactly once, and the degree formula matches the triangulation built edge by edge;
- the samplers: on small polygons, uniform triangulations, uniform dissections and a non-uniform dissection law are drawn with the exact probabilities (for the last one, a chi-square test on the 44 dissections of the hexagon it allows); quadrangulations reach all 12 of the octagon;
- the typical degree laws: simulated degree frequencies against the formulas, for power-law triangulations, uniform dissections and pairs of triangulations;
- the dynamic programming: against complete enumeration for $n \le 8$;
- stacked triangulations and the flip chain: the number of edges is preserved.

## Algorithms in one paragraph

A plane tree is coded by its Łukasiewicz sequence (numbers of children in depth-first order). A sequence whose terms satisfy $\sum (c - 1) = -1$ has exactly one cyclic rotation that codes a tree, so i.i.d. terms conditioned on their sum, rotated, give a BGW tree conditioned on its size. For trees conditioned on their number of leaves, cut the sequence after each leaf: the resulting *units* are i.i.d., and the same rotation argument applies. The degree of a vertex of the polygon is then read on the sequence: for triangulations, $\deg(i) = c(i) + \rho(i)$ where $\rho(i)$ counts the vertices whose subtree ends at $i - 1$; for dissections, $\deg(i)$ is the number of faces on the path between two consecutive leaves of the dual tree, minus one.

## Related projects

- [`bigjump`](https://github.com/loulounassih-prog/bigjump): the same mechanism (the maximum of variables conditioned on their sum) applied to the extremes of equity returns.

## References

- M. D. Atkinson and J.-R. Sack (1992). Generating binary trees at random. *Information Processing Letters* 41(1), 21–23.
- T. Chu and S. Cleary (2015). Expected maximum vertex valence in pairs of polygonal triangulations. *Involve* 8(5), 763–770.
- Z. Gao and N. C. Wormald (2000). The distribution of the maximum vertex degree in random planar maps. *Journal of Combinatorial Theory, Series A* 89(2), 201–230.
- E. Mäkinen (1998). Generating random binary trees: a survey. Report A-1998-3, Department of Computer Science, University of Tampere.

## Citing

See [CITATION.cff](CITATION.cff). The paper will be cited here once it is on arXiv.

## License

MIT, see [LICENSE](LICENSE).

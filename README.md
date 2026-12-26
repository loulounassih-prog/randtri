# randtri

[![tests](https://github.com/loulounassih-prog/randtri/actions/workflows/tests.yml/badge.svg)](https://github.com/loulounassih-prog/randtri/actions/workflows/tests.yml)

**The largest degree in a random triangulation, and what the same mathematics says elsewhere**: stock portfolios, correlation networks, evolutionary trees, sentences, algebras.

This repository is the companion code of a paper in preparation, *The maximum degree of random triangulations and dissections: a probabilistic approach* (E. Nassih). It grew out of a joint work with G. Lasorne and M. Robert, which proves the theorem of Gao and Wormald on uniform triangulations by the Chen–Stein method. The theorem of Gao and Wormald is also checked in Lean in [`lean/gaowormald`](lean/gaowormald), by the argument of the paper: cut out the neighbourhood of a vertex and replace it by a single side. Everything comes from one statement:

> in many random models, the maximum vertex degree behaves like the maximum of $n$ independent copies of an explicit typical degree, uniformly in the level $k$: $\mathbb P(\Delta_n < k) = (1 - \mathbb P(Y \ge k))^n + o(1)$.

## Map of the repository

| folder | content |
|---|---|
| [`randtri/`](randtri) | the library: exact samplers for random triangulations and dissections up to $n = 10^5$ and beyond, predicted and exact laws (numpy only) |
| [`applications/`](applications) | five studies, four of them on real data, each with its question, figure, limits and script (table below) |
| [`verification/`](verification) | the statements of the paper and of our working notes, recomputed from scratch without the library |
| [`lean/`](lean) | proofs checked by a proof assistant: the theorem of Gao and Wormald in full ([`lean/gaowormald`](lean/gaowormald)), and the deterministic steps of the long paper |
| [`examples/`](examples), [`tests/`](tests) | experiments and figures of this page; tests |

| application | question | answer |
|---|---|---|
| [`bigjump`](applications/bigjump) | When a portfolio crashes, does one stock carry the loss? | No: the worst stock carries 6.5% of it, against 98.5% if stocks were independent |
| [`stock_hubs`](applications/stock_hubs) | Are the hubs of a stock network real? | Their size and turnover are those of an ordinary factor model |
| [`phylogeny_ladders`](applications/phylogeny_ladders) | How long are the ladders of evolutionary trees? | As long as in the model of Aldous with β = −1, with no fitted parameter |
| [`sentence_trees`](applications/sentence_trees) | How many groups of words end at once? | Geometric tails, and one side only in most languages |
| [`gentle_algebras`](applications/gentle_algebras) | What does a random gentle algebra look like? | Exact laws when its quiver is a tree; one conjecture in general |

## The main result, seen on samples

![max degree](docs/figures/max_degree.png)

*Law of the maximum degree over 2,000 samples of size $n = 2001$ (bars), against the maximum of $n$ independent typical degrees (red). Reproduced by `examples/figure_max_degree.py`.*

## Status of the statements

| model | typical degree $Y$, $\mathbb P(Y \ge k)$ | status |
|---|---|---|
| uniform triangulation | $(k+2)\,2^{-(k+1)}$ | known (Gao and Wormald, 2000); new probabilistic proof in the paper draft |
| triangulation whose blue tree is BGW($\mu$) conditioned on its size, $\mu$ critical with finite variance | `typical_tail_triangulation(mu)` | proved in the paper draft |
| Boltzmann dissection, dual tree BGW($\mu$) with $\mu_1 = 0$, in three regimes: $\mu$ critical with finite variance; critical in the domain of attraction of a stable law; subcritical with a power-law tail (one giant face) | $(1-\mu_0)^k (1 + k\mu_0)$ | proved in the paper draft |
| dissection weighted by functions of its degrees and face sizes | `typical_tail_weighted(w, u)` | proved in the paper draft when $w_{j+k} \le C w_j w_k$, under a condition on the face weights |
| two independent uniform triangulations, summed degree | negative binomial $(4, 1/2)$ | proved in the paper draft |
| stacked triangulation in dimension $d$ | `typical_tail_stacked(d)` | proved in the paper draft, using a theorem of Kortchemski and Vetter (2026, preprint) |

The paper has not been refereed yet. For uniform triangulations, the new proof of the theorem of Gao and Wormald is checked in full by a proof assistant (folder [`lean/gaowormald`](lean/gaowormald)). For the other models, only the main deterministic steps are checked (folder [`lean`](lean)); the probabilistic estimates and the limit theorems are not.

![large faces](docs/figures/large_faces.png)

*Dissections with very large faces (orange). The maximum degree, in red, stays small, and its law (right) only depends on $\mu_0$. Reproduced by `examples/figure_large_faces.py`.*

## Does this exist already?

Partly, and the library does not claim otherwise:
- **Sampling a uniform triangulation** of a polygon is classical: triangulations are in bijection with binary trees, which linear-time algorithms generate uniformly (Atkinson and Sack, 1992; see the survey of Mäkinen, 1998).
- **Random planar maps**, a different family (triangulations of the sphere, polyhedra, and more), have dedicated samplers, such as [PlanarMap](https://www.lix.polytechnique.fr/~schaeffe/PagesWeb/PlanarMap/index-en.html) (G. Schaeffer, in C) and [Randgeom](https://hef.ru.nl/~tbudd/software/) (T. Budd).
- **The maximum degree of uniform triangulations** has a known limit law (Gao and Wormald, 2000).

What `randtri` adds is the toolbox for the non-uniform models of the paper: exact samplers for BGW trees conditioned on their size or on their number of leaves, for any offspring law; the degrees of the polygon read from the tree in linear time; the typical degree laws and the predictions for the maximum; the exact law of the maximum by dynamic programming, with weights on the degrees and the faces; and the flip chain. We know of no other package that gathers them.

## Install

```bash
pip install -e .             # numpy only
pip install -e ".[test]"     # + pytest
pip install -e ".[plot]"     # + matplotlib, for the figure
pytest -q                    # 15 tests of the library, offline, about 30 seconds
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

# triangulations with weight 5^(number of vertices of degree 0): limit law of the degree of a vertex
q = rt.typical_tail_weighted([5.0] + [1.0] * 80)
print(q[:5])                                   # P(deg >= k) = 2^-k (2 + k sqrt 5) / (1 + sqrt 5), k >= 1
```

## What is inside

| module | content |
|---|---|
| `laws` | offspring distributions: geometric (uniform triangulations), Poisson, binary, critical power laws, uniform dissections, $p$-angulations, $(d+1)$-ary trees, subcritical power laws; laws with infinite support are truncated far in the tail |
| `sampling` | exact samplers from the cyclic lemma: trees conditioned on their size (multinomial counts and rejection), trees conditioned on their number of leaves (cut into *units*, negative binomial counts and uniform compositions), weighted samples for heavy-tailed laws with one giant face, uniform $(d+1)$-ary trees |
| `structures` | from a Łukasiewicz sequence to the triangulation (blue tree), the dissection (dual tree) or the stacked triangulation, with all vertex degrees |
| `theory` | typical degree laws and predictions: $\mathbb P(\Delta_n < k) \approx (1 - q_k)^n$, expected maximum, probability that the maximum is unique |
| `dp` | exact law of the maximum degree for triangulations weighted by their vertex degrees, by dynamic programming |
| `weighted` | dissections weighted by their vertex degrees and face sizes: limit law of a degree (critical point of an infinite system, Perron eigenvector), exact law of the maximum degree |
| `flips` | the flip chain on triangulations |

## Reproducing the experiments

```bash
python examples/max_degree.py          # five models: simulated maximum vs prediction (about 10 s)
python examples/exact_law.py           # exact law by dynamic programming vs Gao-Wormald (about 1 min)
python examples/flip_dynamics.py       # maximum degree along the flip chain from the fan (1 s)
python examples/figure_max_degree.py   # the first figure above (about 20 s)
python examples/figure_large_faces.py  # the second one (about 10 s)
```

A result worth highlighting: for two independent uniform triangulations of the $n$-gon, the expected maximum summed degree, which controls a classical bound on the flip distance between them, is predicted to be $17.89$ for $n = 950$ and $22.76$ for $n = 15\,000$. Chu and Cleary (2015) observed $17.8$ and $22.75$ in simulations.

## How the results are checked

- `verification/check_statements.py` recomputes 23 statements of the paper and of the notes by brute force or by exact recurrences, without the library (about 20 seconds).
- `lean/gaowormald/` holds a complete formal proof of the theorem of Gao and Wormald for uniform triangulations; `lean/` holds formal proofs of the deterministic steps for the other statements.
- Each application has its own tests, which compare its code with complete enumeration or with known cases.

The tests of the library (`tests/test_randtri.py`) compare the samplers and formulas with exact answers:
- the coding: on all trees with up to 7 vertices, the blue tree gives every triangulation exactly once, and the degree formula matches the triangulation built edge by edge;
- the samplers: on small polygons, uniform triangulations, uniform dissections and a non-uniform dissection law are drawn with the exact probabilities (for the last one, a chi-square test on the 44 dissections of the hexagon it allows); quadrangulations reach all 12 of the octagon;
- the typical degree laws: simulated degree frequencies against the formulas, for power-law triangulations, uniform dissections and pairs of triangulations;
- the dynamic programming: against complete enumeration for $n \le 8$, for triangulations and for weighted dissections;
- the limit law of weighted dissections: against the closed formulas known for uniform triangulations, weighted ears and uniform dissections;
- the weighted sampler: against the exact law, in the condensation regime;
- stacked triangulations and the flip chain: the number of edges is preserved.

## Algorithms in one paragraph

A plane tree is coded by its Łukasiewicz sequence (numbers of children in depth-first order). A sequence whose terms satisfy $\sum (c - 1) = -1$ has exactly one cyclic rotation that codes a tree, so i.i.d. terms conditioned on their sum, rotated, give a BGW tree conditioned on its size. For trees conditioned on their number of leaves, cut the sequence after each leaf: the resulting *units* are i.i.d., and the same rotation argument applies. The degree of a vertex of the polygon is then read on the sequence: for triangulations, $\deg(i) = c(i) + \rho(i)$ where $\rho(i)$ counts the vertices whose subtree ends at $i - 1$; for dissections, $\deg(i)$ is the number of faces on the path between two consecutive leaves of the dual tree, minus one.

## References

- M. D. Atkinson and J.-R. Sack (1992). Generating binary trees at random. *Information Processing Letters* 41(1), 21–23.
- T. Chu and S. Cleary (2015). Expected maximum vertex valence in pairs of polygonal triangulations. *Involve* 8(5), 763–770.
- I. Kortchemski and L. Vetter (2026). Rare subtree patterns in size-conditioned Bienaymé trees: Poisson approximation and declumping. arXiv:2607.22291.
- Z. Gao and N. C. Wormald (2000). The distribution of the maximum vertex degree in random planar maps. *Journal of Combinatorial Theory, Series A* 89(2), 201–230.
- E. Mäkinen (1998). Generating random binary trees: a survey. Report A-1998-3, Department of Computer Science, University of Tampere.

## Citing

See [CITATION.cff](CITATION.cff). The paper will be cited here once it is on arXiv.

## License

MIT, see [LICENSE](LICENSE).

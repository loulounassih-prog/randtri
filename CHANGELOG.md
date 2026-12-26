# Changelog

## Unreleased

- New folder `lean/gaowormald`: a complete Lean 4 proof, with Mathlib, of the theorem of Gao and Wormald for uniform triangulations, by the argument of the short version of the paper (Sections 2 and 3). No `sorry`, only Lean's three standard axioms; checked at every change by the workflow `lean-gaowormald`. The library itself is unchanged.
- `lean/gaowormald`: Theorem 3.1 of the paper when every vertex has the same target, any set of pairs `(deg⁻, deg⁺)`: the event "no vertex is marked" (`GW.rare_common_tri`), and the whole law of the number of marked vertices, in total variation, against the binomial law (`GW.rare_common_tri_tv`). Same axioms, no `sorry`.
- The software is now credited to Elouan Nassih alone (`CITATION.cff`, `LICENSE`, `pyproject.toml`). The joint work with G. Lasorne and M. Robert, a probabilistic proof of the theorem of Gao and Wormald by the Chen–Stein method, is cited as such; it is not the proof formalised in `lean/gaowormald`.

## 0.4.0

- One repository for the whole project. New folder `applications`: `stock_hubs`, `phylogeny_ladders`, `sentence_trees`, `gentle_algebras`; the project `bigjump` (0.5.0, formerly a repository of its own) moves there unchanged.
- New folder `verification`: 23 statements of the paper and of the working notes, recomputed without the library.
- README reorganised around a map of the repository. The library itself is unchanged.

## 0.3.0

- New module `weighted`: dissections weighted by functions of their vertex degrees and of their face sizes. Limit law of the degree of a vertex, and exact law of the maximum degree.
- `sample_leaf_weighted`: weighted samples of dissections with heavy-tailed face sizes, including the condensation regime (one giant face), where rejection is hopeless. `subcritical_power_law`.
- Folder `lean`: Lean 4 proofs of the deterministic steps for triangulations, checked at every push.
- README: the statements on pairs, stacked triangulations and dissections with large faces are now proved in the paper draft. New figure (`examples/figure_large_faces.py`).

## 0.2.0

- Review before publication. `stacked_degrees` is now iterative (no recursion limit), with the same output.
- New tests: the leaf-conditioned sampler with a general offspring law against exact probabilities on the hexagon (this branch was not tested), and the typical law of the summed degree of two triangulations.
- README: status of each statement (proved, sketched, conjecture), comparison with existing software, references, figure (`examples/figure_max_degree.py`).
- Continuous integration on Linux and Windows, `CITATION.cff`, `.gitignore`.

## 0.1.0

- First version: laws, exact samplers, degrees of triangulations, dissections and stacked triangulations, typical degree laws, dynamic programming, flip chain.

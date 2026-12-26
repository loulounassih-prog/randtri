# The Gao–Wormald theorem in Lean 4

[![lean-gaowormald](https://github.com/loulounassih-prog/randtri/actions/workflows/lean-gaowormald.yml/badge.svg)](https://github.com/loulounassih-prog/randtri/actions/workflows/lean-gaowormald.yml)

A formal proof, in Lean 4 with Mathlib, of the theorem of Gao and Wormald on the maximum degree of
a uniform random triangulation, by the argument of

> E. Nassih, *Why the degrees of a random triangulation look independent* (manuscript, 2026),

Sections 2 and 3, in the case of the uniform triangulation (`μ_0 = μ_2 = 1/2`) and of one
dissection (`h = 1`). This argument cuts out the neighbourhood of a vertex and replaces it by a
single side. Below, "the paper" means this manuscript, whose numbering we follow. The same theorem
has another probabilistic proof, by the Chen–Stein method, in G. Lasorne, E. Nassih, M. Robert,
*A probabilistic proof of the Gao–Wormald theorem on the maximum degree of random triangulations*
(2026); that proof is not formalised here.

There is no `sorry`, and no axiom beyond Lean's three standard ones:

```
#print axioms GW.gao_wormald_tri
'GW.gao_wormald_tri' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## The statement

```lean
theorem GW.gao_wormald_tri : ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ k : ℕ,
    |(((Tri n).filter (fun D => maxDegTri n D < k)).card : ℝ) / (Tri n).card - (1 - q k) ^ n|
      < ε
```

* `Tri n` is the set of triangulations of the convex polygon with vertices `1, ..., n`: the maximal
  sets of pairwise non-crossing diagonals (`Triangulation.lean`). A diagonal is a pair `(i, j)`
  with `1 ≤ i`, `i + 2 ≤ j ≤ n`, `(i, j) ≠ (1, n)`; two diagonals cross when their endpoints
  interleave strictly.
* `maxDegTri n D` is the maximum over the vertices of the number of diagonals of `D` that end there.
* `q k = (k + 2) / 2^(k + 1)`.

So this is `sup_k |P(Δ_n < k) - (1 - q_k)^n| → 0` for a uniform triangulation, as in Theorem 1.1
of the paper in this case. Along the way, `card_Tri m : (Tri (m + 2)).card = catalan m`.

The proof goes through binary trees. `GW.gao_wormald` (`Final.lean`) is the same statement for the
uniform binary tree with `m` internal nodes:

```lean
theorem GW.gao_wormald : ∀ ε > 0, ∃ N0 : ℕ, ∀ m ≥ N0, ∀ k : ℕ,
    |Pr m (fun t => maxDeg t < k) - (1 - q k) ^ (m + 2)| < ε
```

* `Pr m E` is the uniform probability on the binary trees with `m` internal nodes
  (`BinaryTree.treesOfNumNodesEq m`, of cardinality `catalan m`).
* Such a tree codes a triangulation of the convex polygon with `n = m + 2` vertices
  (`Basic.lean`). The degree of vertex `1` is `leftSpine t - 1`, that of vertex `m + 2` is
  `rightSpine t - 1`, and that of vertex `p + 2` is `x + y`, where `(x, y)` is read on the fringe
  subtree at in-order position `p`. `maxDeg t` is the maximum of these degrees.

`Triangulation.lean` then proves that `t ↦ tri t 1` is a bijection from these trees onto
`Tri (m + 2)` (`tri_inj`, `tri_surj`) and that it carries `maxDeg` to `maxDegTri`
(`maxDegTri_tri_lt_iff`).

## Rare vertices for a common target

The same files also prove the conclusion `P(no vertex is marked) = e^(-λ_n) + o(1)` of
Theorem 3.1, when every vertex has the same target:

```lean
theorem GW.rare_common_tri (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0,
    ∀ G : ℕ × ℕ → Bool, Real.log n ^ 9 * Gen.pG G ≤ 1 → (n : ℝ) * Gen.pG G ≤ Λ →
      |(((Tri n).filter (NoMarkTri G n)).card : ℝ) / (Tri n).card - (1 - Gen.pG G) ^ n| ≤ ε
```

* `G` is the target, any set of pairs `(x, y)`, given by its indicator.
* `degLo D v` and `degHi D v` count the diagonals of `D` from `v` to smaller and to larger
  vertices, `pairTri D v = (degLo D v, degHi D v)`, and `NoMarkTri G n D` says that no vertex
  `v ∈ [1, n]` has `pairTri D v ∈ G` (`GenTri.lean`).
* `Gen.pG G = ∑' (x, y), [G (x, y)] 2^-(x+y+2)` is the probability that two independent
  geometric variables of parameter `1/2` fall in `G` (`GenRare.lean`).

The whole law of the number of marked vertices is also covered:

```lean
theorem GW.rare_common_tri_tv (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0,
    ∀ G : ℕ × ℕ → Bool, Real.log n ^ 9 * Gen.pG G ≤ 1 → (n : ℝ) * Gen.pG G ≤ Λ →
      ∑ j ∈ range (n + 1), |(((Tri n).filter (fun D => markTri G n D = j)).card : ℝ) / (Tri n).card -
        binP n (Gen.pG G) j| ≤ ε
```

* `markTri G n D` is the number of marked vertices of `D` (`GenLawTri.lean`).
* `binP n p j = C(n, j) p^j (1 - p)^(n - j)` (`GenBin.lean`).

So the total variation distance between the number of marked vertices and `Bin(n, p)` tends to
`0`. The paper states it with the Poisson law of parameter `np`; the two are equivalent here,
since `d_TV(Bin(n, p), Poisson(np)) ≤ n p^2 ≤ Λ p → 0` (Le Cam's inequality, classical, not
formalised).

The hypothesis `(log n)^9 p ≤ 1` is weaker than the paper's `(log n)^C p → 0` for every `C`,
and the constant `Λ` is fixed before `ε`, so the bound is uniform over all targets with
`n p ≤ Λ`. Since `|(1 - p)^n - e^(-np)| ≤ n p^2`, this is the statement of the paper for one
target. The proof is the same as for the maximum degree; `Gen*.lean` redo the pocket estimates
for any set of pockets, and the target is first cut at `x + y ≤ 2 log₂ n + 2`. For the whole law,
Step C uses the Bonferroni inequalities for "exactly `j` events", and the total variation is
controlled by the values `j ≤ J` and the binomial tail beyond `J`.

**Scope.** Formalised: Theorem 1.1 for the uniform triangulation and everything it uses, and
Theorem 3.1 for one dissection (`h = 1`) when all vertices share one target (in total variation,
with the binomial law in place of the Poisson law). Not formalised: Theorem 3.1 for several
dissections or for targets that depend on the vertex, Proposition 3.5 (several types of marks),
Corollary 4.1 (position of the vertex of maximum degree), the other Boltzmann dissections, and the
simulations.

## How to check it

What has to be read is the statement, not the proofs: Lean's kernel checks every step of the
proofs, and it refuses the file if one is wrong. So:

1. **Read the definitions used by the statement**: `IsDiag`, `Cross`, `IsTri`, `Tri`, `deg`,
   `maxDegTri` at the start and the end of `GaoWormald/Triangulation.lean`, and `q` in
   `GaoWormald/Sums.lean` (one line). About forty lines in all. Check that they say what the paper
   says. For `rare_common_tri`, also `cnt`, `degLo`, `degHi`, `pairTri`, `NoMarkTri` in
   `GaoWormald/GenTri.lean` and `wpair`, `pG` in `GaoWormald/GenRare.lean`; for
   `rare_common_tri_tv`, also `markTri` in `GaoWormald/GenLawTri.lean` and `binP` in
   `GaoWormald/GenBin.lean`.
2. **Check that the proofs compile**, with nothing assumed. Either look at the GitHub workflow
   `lean-gaowormald` (badge above, tab *Actions*), which does the steps below at each push, or run
   them yourself after installing [elan](https://github.com/leanprover/elan):

   ```
   lake exe cache get        # downloads the compiled Mathlib (a few GB)
   lake build                # compiles every proof; an error means that a proof is wrong
   lake env lean Check.lean  # prints the statement and its axioms, and runs small tests
   ```

   `Check.lean` must print only `propext`, `Classical.choice` and `Quot.sound`. A `sorry` would show
   up as `sorryAx`, and an added axiom under its own name. The workflow also checks that the
   sources contain no `sorry`, no `axiom` and no `native_decide`.

Toolchain `leanprover/lean4:v4.38.0-rc2`, Mathlib commit `ecd4509d8dc5c4a5ad93baf553949474db666a08`
(pinned in `lakefile.toml`). The full build takes a few minutes once the Mathlib cache is in place.

## Files

| File | Content | Paper |
|---|---|---|
| `Basic.lean` | trees, spines, fringe subtrees, degrees, `maxDeg` | §2 |
| `Graft.lean` | grafting and contracting pockets; exact count of trees with prescribed pockets | Lemma 3.2 (i) |
| `Estimates.lean` | `ζ m = catalan m / 4^m`: two-sided bounds, partial sums, ratios | Lemma 2.1 (i) |
| `Spine.lean` | generating series of spines, forests and pockets | (4), (5) |
| `Forest.lean` | point bound and partial sums for forests | Lemma 2.1 (ii), (iii) |
| `Sums.lean` | `q k`, geometric moments, square sums | |
| `Pockets.lean` | weights of marked pockets, local ones close to `q k` | Lemma 3.2 (ii), (iii) |
| `Fringe.lean` | laminarity, fringe of a fringe, one-position probabilities | |
| `Marked.lean` | one vertex; expected numbers of marked and of non-local vertices | Lemmas 2.2, 3.3 |
| `Nested.lean` | two marked vertices in one pocket | Lemma 3.4 |
| `Family.lean` | separated families, and a separated family plus one close pair | Steps 2, 3 |
| `Bonf.lean` | Bonferroni inequalities, for events and for the binomial | |
| `Poisson.lean` | Steps A–C: from `maxDeg` to isolated local marked vertices to `(1 - qL)^|I|` | Theorem 3.1 |
| `Main.lean` | the master inequality, all error terms explicit | |
| `Final.lean` | the limit, and the theorem for all `k` by monotonicity | Theorem 1.1 (trees) |
| `Triangulation.lean` | diagonals, triangulations, the bijection with trees, degrees | §2, Theorem 1.1 |
| `GenFamily.lean` | separated families and close pairs, for any set of pockets | Steps 2, 3 |
| `GenPoisson.lean` | Steps B and C for any set of pockets | Theorem 3.1 |
| `GenTarget.lean` | a target bounded in `x + y`: its pockets and their weight `qG` | Lemma 3.2 |
| `GenMain.lean` | the master inequality for a bounded target | |
| `GenFinal.lean` | the limit for a bounded target (`rareG`) | |
| `GenRare.lean` | any target: its weight `pG`, the cut at `x + y ≤ K` (`rare_common`) | Theorem 3.1 (trees) |
| `GenTri.lean` | the two halves of the degree, read on the tree; `rare_common_tri` | Theorem 3.1 |
| `GenBin.lean` | binomial law, Bonferroni for exactly `j` events, total variation | |
| `GenLaw.lean` | the law of the number of marked vertices, bounded target (`rareGj`) | Theorem 3.1 |
| `GenLawTri.lean` | any target, total variation (`rare_common_tv`, `rare_common_tri_tv`) | Theorem 3.1 |

## Differences with the written proof

The structure is that of the paper; some steps are done differently, because it was simpler to
formalise:

* All probabilities are finite weighted sums over trees; no measure theory.
* The forest point bound is `Fz K s ≤ (1/2) K^3 2^K (s + K)^(-3/2)`, weaker in `K` than Lemma 2.1;
  only powers of `log n` are lost.
* "No pocket" (Lemma 3.3) is proved in expectation over the positions, which removes the position
  constraints.
* "Two vertices in one pocket" (Lemma 3.4) is an induction along the spine of the pocket.
* Instead of the method of moments, the proof uses the isolated local marked vertices (no other
  one within `2L`), the Bonferroni inequalities on both sides, and compares directly with
  `(1 - qL)^|I|` through the Bonferroni inequalities for independent events; there is no
  exponential.
* The scale is `L = (k + 1)^10`, a function of `k`; in the range `η ≤ n q_k ≤ Λ` every error is then
  a function of `k` that tends to `0`.
* The values of `k` outside this range are handled by monotonicity, as in the paper.

## Credits

The formalisation was written by Claude (Anthropic) and checked by Lean's kernel.

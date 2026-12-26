# Blueprint: the Gao–Wormald theorem in Lean

Goal: a complete Lean 4 + Mathlib proof, with no `sorry` and no added axiom, of Theorem 1.1 of
`4_papier/paper_short.typ` (E. Nassih, *Why the degrees of a random triangulation look
independent*), in the case of the uniform triangulation and of one dissection (`h = 1`); the
numbering below is that of this manuscript:

    sup_k | P(Δ_n < k) - (1 - q_k)^n | → 0,   q_k = (k + 2) / 2^(k + 1),

for a uniform triangulation of the convex n-gon.

The proof follows the paper, written in the language of binary trees, where every probability is a
finite weighted sum. No measure theory is needed.

## 0. Coding

* `Tree Unit` (Mathlib). A tree with `N` leaves codes a triangulation of the `(N + 1)`-gon with root
  side `(1, N + 1)`. Leaf `j` (0-based) is the side `(j + 1, j + 2)`.
* Weight `w T := 2^(-numNodes T)`, where `numNodes` counts all vertices (`2N - 1`).
* `Z N := Σ_{T, N leaves} w T = catalan (N - 1) / 2^(2N - 1)`.
* Probability under the uniform law: `P_N E := (Σ_{T, N leaves, E T} w T) / Z N`.
* Spines: `leftSpine nil = 0`, `leftSpine (node l r) = 1 + leftSpine l`; same for `rightSpine`.
* Degree pairs of the vertices `2, ..., N` in order:
  `degPairs nil = []`, `degPairs (node l r) = degPairs l ++ [(rightSpine l, leftSpine r)] ++ degPairs r`.
  The pair of vertex `i` is `(deg⁻ i, deg⁺ i)`: diagonals to smaller, to larger vertices.
* `deg 1 = leftSpine T - 1`, `deg (N + 1) = rightSpine T - 1`.
* `Δ T := max (deg 1) (deg (N + 1)) (max over degPairs of x + y)`.
* Layer 2 (at the end): triangulations as maximal sets of non-crossing diagonals of the polygon
  with vertices `1, ..., n`, and a bijection with trees that preserves degrees, so that the final
  statement is about triangulations.

## 1. Elementary estimates (no probability)

* E1 `centralBinom n * sqrt (3n + 1) ≤ 4^n` and `4^n ≤ 2 sqrt n * centralBinom n` (n ≥ 1), by induction.
* E2 `Σ_{m < M} catalan m / 4^m = 2 - 2 centralBinom M / 4^M`, by telescoping. Hence
  `Σ_{N ≤ M} Z N = 1 - centralBinom M / 4^M` and the tail `Σ_{N > M} Z N ≤ (3M + 1)^(-1/2)`.
* E3 `c N^(-3/2) ≤ Z N ≤ C N^(-3/2)`; `Z (N + 1) / Z N = (2N - 1) / (2N + 2)`; hence
  `1 ≤ Z (N - s) / Z N ≤ (1 + 3 / (2(N - s)))^s` and `Z (N - s) / Z N ≤ C` for `s ≤ N / 2`.
* E4 `q_k = (k + 2) / 2^(k + 1)`, `q_(k+1) ≥ q_k / 2`, and `n q_k ≤ Λ` forces `k ≥ log₂ n - O(log log n)`.

## 2. Forests (Lemma 2.1 of the paper)

`F K M := Σ_{(T_1..T_K), Σ leaves = M} Π w T_j` (the law of `S_K`).
* F1 `Σ_{M} F K M ≤ 1` over any finite range.
* F2 tail: `Σ_{M ≥ x} F K M ≤ K (3 ⌊x / K⌋ - 2)^(-1/2)`: one tree has at least `x / K` leaves.
* F3 point: `F K M ≤ C K^(5/2) M^(-3/2)`: one tree has at least `M / K` leaves, use E3.
  (Weaker in `K` than the paper's `C K M^(-3/2)`; only polylog factors are lost, which the proof
  tolerates since `K = O(log n)`.)

## 3. Decompositions (exact identities)

* D1 Spine bijection: trees with `rightSpine = a` ↔ `a`-tuples of trees (the left subtrees along the
  spine). `w T = 2^(-(a + 1)) Π w Q_j`, leaves add up plus one.
* D2 Pocket of a vertex: the fringe subtree `θ` at its apex node (the node whose left subtree ends at
  the vertex). `θ = node A B`, pair `(rightSpine A, leftSpine B)`; by D1, `θ` ↔ `d = x + y` pieces and
  `2 w θ = 2^(-(d + 2)) Π w(pieces)`, `leaves θ = 2 + Σ leaves(pieces)`.
* D3 Contraction: for pairwise disjoint leaf intervals `I_l = [a_l, a_l + s_l)` and trees `θ_l` with
  `s_l` leaves, `#{T, N leaves : T has fringe θ_l on I_l for all l} = catalan (N - Σ (s_l - 1) - 1)`.
  In weights: `P_N(...) = Π 2 w θ_l · Z (N - Σ (s_l - 1)) / Z N`. (Lemma 3.2 (i).)
* D4 Laminarity: two fringe subtrees are disjoint or nested.

## 4. Probabilistic lemmas

* L1 One vertex (Lemma 2.2): `P_N(pair at p = (x, y)) ≤ C (d + 1)^(5/2) 2^(-d)`; same for
  `deg 1`, `deg (N + 1)` via the spine decomposition of the root.
* L2 Pocket sums (Lemma 3.2 (ii), (iii)):
  `Σ_{θ pocket, pair (x, y)} 2 w θ ≤ 2^(-(d + 2))`, and the pockets with more than `L` leaves weigh at
  most `2^(-(d + 2)) · d (3 ⌊(L - 2)/d⌋ - 2)^(-1/2)`.
* L3 No pocket (Lemma 3.3): for `L < p < N - L`, `P_N(pair (x, y), pocket > L leaves) ≤ C (log n)^c L^(-1/2) 2^(-d)`.
* L4 Two vertices in one pocket (Lemma 3.4), in weights: the pockets of `p` containing `p'` with given
  pairs weigh at most `C (d + 1) (d' + 1)^(5/2) 2^(-d) 2^(-d')`.

## 5. Poisson limit (Theorem 3.1, specialised)

Targets `{x + y ≥ k}` at every vertex, `L = ⌊(log n)^c⌋`, `I = (L, N - L)`.
* X  = number of marked local vertices in `I`;
  X' = those with no other marked local vertex at distance `≤ 2L`.
* P1 `P(some marked vertex outside I or not local) → 0` (L1, L3).
* P2 close pairs: `Σ_{p ≠ p', |p - p'| ≤ 2L} P(both marked local) → 0` (D3, D4, L2, L4).
* P3 distant tuples: for `r` positions pairwise `> 2L` apart,
  `P(all marked local) = (1 + o(1)) q_k^r`, uniformly (D3, L2, E3).
* P4 `E[(X')_r] = λ^r + o(1)` uniformly in `k` with `n q_k ≤ Λ`, `λ = n q_k` (P2, P3; the lower bound
  uses P2 with one extra distant tuple).
* P5 Bonferroni (already in `randtri/lean/RandTri/Bonferroni.lean`, to port):
  `P(X' = 0) = e^(-λ) + o(1)`.
* P6 `P(Δ < k) = P(no marked vertex)`, and `|P(no marked) - P(X' = 0)| → 0` (P1, P2).

## 6. Main theorem

Monotonicity in `k` and `q_(k+1) ≥ q_k / 2` handle the `k` with `n q_k > Λ`; then `Λ → ∞`.
`|e^(-n q_k) - (1 - q_k)^n| ≤ n q_k^2`.

## Refinements decided during the work

* Normalisation: `ζ m := catalan m / 4^m` (so `ζ m = 2 Z(m+1)`), `g a := ζ a / 2`, forest
  `F K s := Σ_{a_1+...+a_K = s} Π g(a_l)` (node counts). Pocket `θ` with `j` nodes weighs `4^(-j)`;
  `P_m(fringe at p = θ) = 4^(-j) ζ(m - j) / ζ m` (Graft.lean).
* `R x i := Σ_{A ∈ trees i, rightSpine A = x} 4^(-i) = 2^(-x) F x (i - x)`; `leftSpine` by mirror symmetry.
* Bounds: `(1/2) B(m) ≤ ζ m ≤ B(m)` with `B(m) = (m+1)^(-3/2)`; `F K s ≤ D K^(5/2) (s+K)^(-3/2)`
  by induction on `K`, splitting the first tree at `s/(K+1)` nodes (the constant closes exactly).
* L1: `P_m(pair at p = (x,y)) ≤ 2^(-(d+1)) F (d+1) (m-1-d) / ζ m ≤ C (d+1)^(5/2) 2^(-d)`.
* L3 needs the position constraint (inner pieces of `A` have `≤ p` nodes, of `B` `≤ m-1-p`):
  split on the outer piece `O ≥ m/2` (then use the tail of `F`) or `iA ≥ m/4` or `iB ≥ m/4`.
* L4 by induction on the spine length `x`, with the junction case using
  `Σ_{A'} 4^(-i) [leftSpine A' = y', rightSpine A' = x-1] ≤ 2^(-(x+y'-1))`.
* Poisson: work with `X'` = marked local vertices with no other marked local vertex within `2L`.
  Every estimate reduces to one separated family plus at most one close pair (nested or disjoint);
  laminarity lemma D4 says which. Binomial moments `S_r` and the Bonferroni inequalities, no
  method of moments, no subsequences.
* Restrict to `η ≤ n q_k ≤ Λ` in the Poisson part; then `k ≤ 2 log₂ n`.

## Status

Done, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. About 9 500 lines.

* Layer 1, the whole proof for binary trees: `GW.gao_wormald` in `Final.lean`
  (Basic, Graft, Estimates, Spine, Forest, Sums, Pockets, Fringe, Marked, Nested, Family, Bonf,
  Poisson, Main, Final).
* Layer 2, triangulations: `Triangulation.lean`. A triangulation of `[1, n]` is a maximal set of
  pairwise non-crossing diagonals; `t ↦ tri t 1` is a bijection from the trees with `m` nodes onto
  the triangulations of `[1, m + 2]` (`tri_inj`, `tri_surj`, `card_Tri`), the degrees are read on
  the tree (`deg_tri_first`, `deg_tri_last`, `deg_tri_mid`), and `GW.gao_wormald_tri` is the
  theorem for uniform triangulations.

* Layer 3, one common target (`Gen*.lean`, about 2 400 lines): Theorem 3.1 for the event
  "no vertex is marked" when every vertex has the same target `G ⊂ ℕ²`, under
  `(log n)^9 pG ≤ 1` and `n pG ≤ Λ` (`GW.rare_common_tri`). The pocket estimates are redone for
  any set of pockets; a marked vertex of `G` is marked for the threshold `x + y ≥ k`, where `k` is
  the least `x + y` in `G`, so the earlier bounds apply. The target is cut at
  `x + y ≤ 2 log₂ n + 2`; the rest has weight at most `q (K + 1) ≤ n^-2` up to powers of `log n`.
  `degLo` and `degHi` split the degree by direction (`pair_tri_mid`).
* Layer 4, the law of the number of marked vertices for one common target (`GenBin`, `GenLaw`,
  `GenLawTri`, about 1 600 lines): `|P(X = j) - P(Bin(n, pG) = j)| → 0` for each `j ≤ J`
  (Bonferroni for exactly `j` events, then the same comparisons as for `j = 0`), and the total
  variation from the first `J + 1` values and the tail `P(Bin(n, p) > J) ≤ (np)^(J+1)/(J+1)!`
  (`GW.rare_common_tri_tv`). The Poisson law of the paper is replaced by the binomial law
  (equivalent, by Le Cam's inequality `d_TV ≤ n p^2`, not formalised).

Not formalised: Theorem 3.1 for targets that depend on the vertex, Proposition 3.5 (several types of marks), Corollary 4.1 (position of the
vertex of maximum degree), and the simulations of Section 4.

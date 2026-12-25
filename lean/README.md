# Lean 4 verification of the deterministic steps

This folder holds two Lean projects:

* this one, for the long paper below: the deterministic steps only, without Mathlib;
* [`gaowormald/`](gaowormald), for the short paper *A probabilistic proof of the Gao–Wormald
  theorem on the maximum degree of random triangulations*: the whole proof of its main theorem,
  stated for uniform triangulations, with Mathlib. See its README.

Lean files that go with the paper *The maximum degree of random triangulations and dissections: a probabilistic approach*. No dependency (Mathlib is not needed), no `sorry`, no added axiom.

## What is proved

| file | statement in the paper | main theorems |
|---|---|---|
| `RandTri/BlueTree.lean` | Prop. 2.1 (iii), and with Prop. 3.2: degrees read by the backward walk | `deg_eq`, `deg_first`, `deg_last`, `deg_reading` |
| `RandTri/Bijection.lean` | Prop. 2.1 (ii): triangulations ↔ plane trees | `luk`, `injective`, `surjective` |
| `RandTri/Walks.lean` | Prop. 3.2, first assertion; Lemma 3.1: exactly one rotation is a tree; Lemma 4.1 (i): time reversal; Lemma 4.9, steps (ii) and (iii) | `reading`, `cyclic_lemma`, `reversal`, `strictAnti_zero`, `shifted_walk` |
| `RandTri/Pairs.lean` | Section 6: arcs, shifts and clusters | `shift_after`, `arc_zero`, `arc_one`, `three_points` |
| `RandTri/Bonferroni.lean` | the inequality behind Lemma 5.2 | `bonferroni` |

A triangulation is defined recursively: an edge, or the triangle on the base with a triangulation on each of its two other sides. `noncrossing` and `length_edges` check that this gives `n - 3` non-crossing diagonals. That every maximal set of non-crossing diagonals is of this form is classical and is not proved here.

## What is not proved

The probabilistic part: the estimates of Section 4 (sizes, density of a window, long pockets, deviation, the probabilistic part of the two-point lemma), the factorial moments, the limit theorems, and Sections 7 to 9. **These files do not certify the main theorems.**

## Run it

Install [elan](https://github.com/leanprover/elan), then in this folder:

```bash
lake build               # compiles every proof; an error means that a proof is wrong
lake env lean Check.lean # lists the axioms used, and tests the definitions on Figure 2
```

Without installing anything: the GitHub workflow `lean` does this at each push (tab *Actions*).

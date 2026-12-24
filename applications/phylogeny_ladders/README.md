# How long are the ladders of evolutionary trees?

In the tree of a group of species, a **ladder** is a chain of ancestors where, at each step, one of the two lineages is a single leaf. Colijn and Gardy (2014) use ladders to read how an epidemic spread. In the triangulation dual to the tree, a ladder is a fan. So our method gives the law of the longest ladder of a random tree, and we can compare it with real ones.

**Data.** 1,500 studies drawn at random from the Open Tree of Life repository; 665 of them contain a fully resolved tree with at least 20 leaves (we keep the largest one). The figure uses the 388 trees that have a specified root and at most 1,500 leaves.

![figure](results/figure.png)

*(a) Longest ladder against the number of leaves. Grey: each tree. Red: means by size, with 95% intervals. Lines: means predicted by three models of random trees, without any fitted parameter. (b) Distribution over the 388 trees.*

## Findings

| model | predicted mean | observed mean | gap, in standard errors | trees beyond the 5% threshold (expected) |
|---|---|---|---|---|
| Yule (all lineages split at the same rate) | 3.33 | 3.92 | +12.3 | 11.6% (2.6%) |
| **Aldous, β = −1** | **3.98** | **3.92** | **−0.9** | **4.9% (3.1%)** |
| uniform (all trees equally likely) | 5.55 | 3.92 | −17.7 | 1.3% (3.6%) |

1. **The two textbook models fail, in opposite directions.** Published trees have longer ladders than the Yule model, and shorter ones than the uniform model.
2. **The model of Aldous with β = −1 gives the right mean, with no parameter to fit.** It was already known to match the *balance* of published trees (Blum and François, 2006). Ladders are a test on another feature.
3. **It is not perfect.** A few trees have very long ladders (30 for a tree of 230 leaves). With the trees whose root is not specified, 655 trees in all, the mean is 4.11 against a prediction of 3.97, a gap of 3.1 standard errors; an arbitrary root lengthens some ladders.

## What is exact and what is not

The three curves are exact: `ladders.py` computes the law of the longest ladder for every size up to 1,500 by a recurrence, and the tests compare it with complete enumeration. For large trees the longest ladder grows like log₂ n in the uniform model (proved) and like log n / log log n in the Yule model (heuristic).

## Limits

Studies are not independent draws: they share species and methods. Many authors keep one outgroup species, which adds a step at the root. Trees with unresolved nodes are left out.

## Run

```bash
python run.py             # 10 seconds: trees.csv is in the repository
python collect.py         # only to rebuild trees.csv: downloads the 1,500 studies
```

## References

- D. Aldous (1996). Probability distributions on cladograms. In *Random Discrete Structures*, 1–18.
- M. Blum, O. François (2006). Which random processes describe the tree of life? A large-scale study of phylogenetic tree imbalance. *Systematic Biology* 55, 685–691. [doi](https://doi.org/10.1080/10635150600889625)
- C. Colijn, J. Gardy (2014). Phylogenetic tree shapes resolve disease transmission patterns. *Evolution, Medicine, and Public Health* 2014, 96–108. [doi](https://doi.org/10.1093/emph/eou018)
- Data: [Open Tree of Life, phylesystem-1](https://github.com/OpenTreeOfLife/phylesystem-1), commit `6607d70`.

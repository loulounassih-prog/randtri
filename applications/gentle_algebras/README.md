# Random gentle algebras

A *gentle algebra* is given by a small diagram: points, arrows, and a rule that says which products of two consecutive arrows are zero. Algebraists meet these algebras in cluster theory and in the geometry of surfaces. This module draws one **uniformly at random**, in linear time, and computes its main invariants. We know of no other sampler.

```python
import numpy as np
from gentle import random_gentle

A = random_gentle(100_000, np.random.default_rng(0))     # less than 0.1 s
A.loewy_length, A.global_dimension, A.dimension          # longest non-zero path, longest chain of relations, size
A.surface()                                              # genus, boundary components, closed threads
A.ag_invariant()                                         # derived invariant of Avella-Alaminos and Geiss
```

`from_quadrangulation` turns a quadrangulation drawn by [`randtri`](../../README.md) into the algebra whose diagram is a tree (an iterated tilted algebra of type A).

![figure](results/figure.png)

*(a) Mean Loewy length: algebras whose diagram is a tree, and all gentle algebras. Lines: predictions. (b) Probability that the global dimension is finite.*

## What is known, and what is not

| statement | status |
|---|---|
| diagram a tree: Loewy length and global dimension + 1 have the same law, about log₃ N + log₃ log₃ N, and are asymptotically independent | proved |
| any diagram: exact number of algebras with N labelled points: 2, 21, 544, 25 847, … | proved, and checked by listing them for N ≤ 4 |
| any diagram: Loewy length about √(2N) (½ log 2N + Gumbel) | proved |
| given a finite global dimension, Loewy length and global dimension + 1 are exchangeable, for every N | proved |
| the global dimension is finite with probability about 1/√(2N) | **conjecture**: simulated 0.0249 ± 0.0028 (95%) for N = 1000, conjectured 0.0224 |
| any diagram: connected with probability 1 − O(1/N); the genus of its surface, divided by N, tends to 1/2; about ½ log 2N closed threads | proved |
| finer law of the genus, of the global dimension when it is finite | open |

The proofs are in our working notes (chapter G). They have not been refereed.

## Run

```bash
pytest test_gentle.py
python run.py            # about 1 minute
```

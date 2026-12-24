# Applications

The paper studies one mechanism: **the largest of many quantities that are almost independent, but tied by one global constraint**. In a triangulation, the quantities are the degrees and the constraint is the number of edges. The same mechanism, or the same object, appears in other fields. Each folder takes one question, answers it on data, and says what the theory does and does not explain.

| folder | question | link with the paper | answer |
|---|---|---|---|
| [`bigjump`](bigjump) | When a portfolio crashes, does one stock carry the loss? | a maximum conditioned on a sum | No: the worst stock carries 6.5% of the loss, against 98.5% if stocks were independent |
| [`stock_hubs`](stock_hubs) | Are the hubs of a stock network real? | the network is a stacked triangulation | Their size and their turnover are those of an ordinary factor model |
| [`phylogeny_ladders`](phylogeny_ladders) | How long are the ladders of evolutionary trees? | a ladder is a fan of the dual triangulation | As long as in the model of Aldous with β = −1; the Yule and uniform models fail |
| [`sentence_trees`](sentence_trees) | How many groups of words end at once? | this number is a vertex degree | Geometric tails, and one side only in most languages |
| [`gentle_algebras`](gentle_algebras) | What does a random gentle algebra look like? | a triangulation or a quadrangulation defines the algebra | Exact laws when the quiver is a tree; one conjecture in general |

Each folder has the same layout: a `README.md` (question, findings, limits), one module with the method, `run.py` that redoes the study, a test file, and `results/` with the figure and every number quoted. `bigjump` is larger and is a package of its own. Data are downloaded on the first run and are not copied here.

```bash
pip install numpy pandas matplotlib pytest
python applications/phylogeny_ladders/run.py
```
